import SevenCheck0
import SevenCheck1
import SevenCheck2
import SevenCheck3
import SevenCheck4
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
OMA statement guard (trusted; tools/check.sh inserts this file right after a submission's imports).

  #oma_guard <kind> <solution> <target> [args]

checks, from the environment alone, that the submitted theorem proves the catalogued statement. No term is
elaborated, so nothing the submission declares (instances, coercions, section variables, shadowing names, unification
hints) can take part: the expected type is built from constants, and the kernel type-checks the closed declaration
`theorem _ : <expected> := @<solution>.{us}` under a fixed budget of heartbeats. Every name is absolute and exact
(no namespace or `open` applies); names are identifiers, escaped with «» where Lean needs it.

  kind      proof | disproof | value <placeholder> | reduction [<H1> <H2> ...]
  target    `@X`: the statement is the TYPE of constant X (catalogue theorems, `type_of% @X`)
            `X` : the statement is the proposition X itself (a step target)

Expected type: proof `S`, disproof `¬ S`, value `<placeholder> = OMA.answer → S`, reduction `H1 → ... → S`,
where S is the statement. The target (and a placeholder) must come from an imported module, never from the file.
The kind is an identifier, not a keyword: the command adds no token but `#oma_guard` to the submission's grammar.
-/
-- scoped: nothing here may change how the submission that follows resolves its names
section
open Lean Elab Command

syntax (name := omaGuardCmd) "#oma_guard " ident ident "@"? ident (ppSpace ident)* : command

/-- The kernel's budget for the comparison: a fixed one, whatever `set_option … in` wraps the command. -/
private def omaGuardOpts : Options :=
  maxRecDepth.set (maxHeartbeats.set {} 200000) 512

private def omaFind (env : Environment) (n : Name) : CommandElabM ConstantInfo := do
  match env.find? n with
  | some c => pure c
  | none => throwError "OMA guard: unknown constant {n}"

private def omaImported (env : Environment) (c : ConstantInfo) : CommandElabM Unit := do
  if (env.getModuleIdxFor? c.name).isNone then
    throwError "OMA guard: {c.name} is declared in this file, not the catalogue's"

/-- Universe parameters in order of first occurrence (how Lean names and orders a theorem's own). -/
private def omaLevelOrder (e : Expr) : List Name :=
  (collectLevelParams {} e).params.toList

private def omaPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (omaPerms xs).flatMap fun l => (List.range (l.length + 1)).map fun i => l.take i ++ x :: l.drop i

/-- Kernel-check a declaration under the fixed budget, without adding it: `none` if it type-checks. -/
private def omaKernelCheck (env : Environment) (decl : Declaration) : Option Kernel.Exception :=
  match Kernel.Environment.addDecl env.toKernelEnv omaGuardOpts decl with
  | .ok _ => none
  | .error e => some e

private def omaBudget : Option Kernel.Exception → Bool
  | some .deterministicTimeout | some .excessiveMemory | some .deepRecursion | some .interrupted => true
  | _ => false

@[command_elab omaGuardCmd] def elabOmaGuard : CommandElab := fun stx => do
  let env ← getEnv
  let kind := stx[1].getId.toString
  let sol := stx[2].getId
  let isType := !stx[3].isNone
  let tgt := stx[4].getId
  let rest := stx[5].getArgs.toList.map (·.getId)
  let s ← omaFind env sol
  unless s matches .thmInfo _ do throwError "OMA guard: {s.name} is not a theorem"
  let us := s.levelParams.map Level.param
  let t ← omaFind env tgt
  omaImported env t
  -- the statement: the target's type (`@X`) or the target itself (a Prop constant), over the target's universes
  let S := if isType then t.type else mkConst t.name (t.levelParams.map Level.param)
  unless t.levelParams.length == s.levelParams.length do
    throwError "OMA guard: {s.name} has universe parameters {s.levelParams}, the statement {t.levelParams}"
  -- what goes around the statement, built (and the value's answer checked) once
  let wrap : Expr → Expr ← match kind, rest with
    | "proof", [] => pure id
    | "disproof", [] => pure mkNot
    | "value", [ph] => do
        let p ← omaFind env ph
        omaImported env p
        let a ← omaFind env `OMA.answer
        unless p.levelParams.isEmpty && a.levelParams.isEmpty do
          throwError "OMA guard: universe polymorphic value"
        -- `def _ : <placeholder's type> := OMA.answer`, checked by the kernel like the rest
        let dv : DefinitionVal :=
          { name := Name.mkNum `_oma_guard 1, levelParams := [], type := p.type, value := mkConst a.name,
            hints := .opaque, safety := .safe }
        let r := omaKernelCheck env (.defnDecl dv)
        if omaBudget r then throwError "OMA guard: the kernel ran out of budget checking OMA.answer's type"
        if r.isSome then throwError "OMA guard: OMA.answer must have the placeholder's type {p.type}"
        let lvl ← liftTermElabM <| Meta.getLevel p.type
        pure fun S => mkForall `h .default (mkApp3 (mkConst ``Eq [lvl]) p.type (mkConst p.name) (mkConst a.name)) S
    | "reduction", hs => do
        let mut cs : Array Name := #[]
        for h in hs do
          let c ← omaFind env h
          unless c.levelParams.isEmpty do throwError "OMA guard: universe polymorphic hypothesis {c.name}"
          cs := cs.push c.name
        pure fun S => cs.foldr (fun c e => mkForall `h .default (mkConst c) e) S
    | _, _ => throwError "OMA guard: bad command"
  -- The statement's universe parameters must map one-to-one onto the solution's. The renaming that matches their
  -- orders of first occurrence in the two types is the likely one (Lean orders undeclared parameters its own way), so
  -- it is tried first; then, for at most 5 parameters, every other one, stopping at the first that type-checks.
  let tOrder := omaLevelOrder t.type ++ t.levelParams.filter (!(omaLevelOrder t.type).contains ·)
  let sOrder := omaLevelOrder s.type ++ s.levelParams.filter (!(omaLevelOrder s.type).contains ·)
  let firstFor := t.levelParams.map fun n => Level.param (sOrder.getD (tOrder.idxOf n) n)
  let others := if us.length ≤ 5 then (omaPerms us).filter (· != firstFor) else []
  let mut last : Option Kernel.Exception := none
  for ls in firstFor :: others do
    let expected := wrap (S.instantiateLevelParams t.levelParams ls)
    -- `theorem _ : <expected> := @<solution>.{us}`, checked and dropped
    let tv : TheoremVal :=
      { name := Name.mkNum `_oma_guard 0, levelParams := s.levelParams, type := expected, value := mkConst s.name us }
    let r := omaKernelCheck env (.thmDecl tv)
    if r.isNone then
      logInfo m!"OMA guard: ok"
      return
    if omaBudget r then
      throwError "OMA guard: the kernel ran out of budget comparing {s.name} with the catalogued statement"
    last := r
  match last with
  | some (.declTypeMismatch ..) | none =>
      throwError "OMA guard: {s.name} does not have the catalogued statement's type"
  | some _ => throwError "OMA guard: the kernel could not check {s.name} against the catalogued statement"

end

section
namespace D7Q.Stripe
lemma tables (n:ℕ):
  grid3.get 0 n=rGrid 3 2 n∧grid3.get 1 n=rGrid 3 3 n:=by
 have h:=sound grid3 (cell3 smallQ2 smallP 2) (cell3 smallQ2 smallP 3)
  (by decide +kernel) runs n
 rw [cell3_eq smallQ2_eq smallP_eq 2 (by decide) (by decide),
   cell3_eq smallQ2_eq smallP_eq 3 (by decide) (by decide)] at h
 exact h
lemma two_eq:grid3.get 0=rGrid 3 2:=funext fun n=>(tables n).1
lemma three_eq:grid3.get 1=rGrid 3 3:=funext fun n=>(tables n).2
lemma stage3:LayerCorrect 3 layer3:=layer3_correct two_eq three_eq
end D7Q.Stripe
end
section
namespace D7Q.Stripe
lemma stage4:LayerCorrect 4 layer4:=layer4_correct stage3 all4first all4last
end D7Q.Stripe
end
section
open Finset
namespace D7Q.Grouped
open Stripe
lemma endpoints7 (n:ℕ):
  Valid7 (node7 grid7 n true) true
   (sSpec (groupCell 7 smallP (layer6 4) true) n)∧
  Valid7 (node7 grid7 n false) false
   (sSpec (groupCell 7 smallP (layer6 3) false) n):=by
 have t:=sound7 grid7 (cell7 grid6k4 0 true) (cell7 grid6k2 1 false)
  (by decide +kernel) all7 n
 rw [cell7_eq,cell7_eq] at t
 exact t
lemma loss7_of_two (h3:layer6 3=rGrid 6 3) (h4:layer6 4=rGrid 6 4)
  (i:ℕ):loss7 i=reflectL 7 (rGrid 7) 4 i:=by
 by_cases hi:i<65536
 ·have hi':(i:ℤ)<65536:=by omega
  have he:((i:ℤ)-65536).natAbs=65536-i:=by omega
  obtain ⟨ev,ec⟩:=(endpoints7 (65536-i)).2
  rw [loss7,if_pos hi,ev]
  exact (loss7_neg smallP_eq h3 _ hi' (by rw [he]) ec).symm
 ·have hi':65536≤(i:ℤ):=by omega
  have he:((i:ℤ)-65536).natAbs=i-65536:=by omega
  obtain ⟨ev,ec⟩:=(endpoints7 (i-65536)).1
  rw [loss7,if_neg hi,ev]
  exact (loss7_pos smallP_eq h4 _ hi' (by rw [he]) ec).symm
lemma loss7_eq (h:Stripe.LayerCorrect 6 Stripe.layer6) (i:ℕ) (_hi:i≤131072):
  loss7 i=reflectL 7 (rGrid 7) 4 i:=
 loss7_of_two (h 3 (by decide) (by decide)) (h 4 (by decide) (by decide)) i
end D7Q.Grouped
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open VTable
open D7Q.Across (contribution massQ_eq loss_eq correction F_eq P_eq)
open Stripe (LayerCorrect)
open Finset
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
lemma layers_ok (l5:LayerCorrect 5 Stripe.layer5) (l6:LayerCorrect 6 Stripe.layer6):Layers:=by
 intro d hl hu
 interval_cases d
 ·exact Across.stage2
 ·exact Stripe.stage3
 ·exact Stripe.stage4
 ·exact l5
 ·exact l6
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
lemma loss (layers:Layers) (d k:ℕ) (hd:3≤d) (hu:d≤7) (hk:k<d)
  (endpt:d=7→k=4):D7Q.interp (B d k)=tab (reflectL d (rGrid d) k):=by
 unfold B
 split
 ·next h=>
  rw [endpt h,h]
  exact interp_ok _ _ (Grouped.loss7_eq (layers 6 (by decide) (by decide)))
 ·exact loss_eq (layers d (by omega) (by omega)) (by omega)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
lemma job_ok (layers:Layers) (w:Witness) (i j:Kind) (hj:j∈kinds) (z:Job)
  (ok:Good z) (fits:matchesJob w i j z=true):
  bufferedColumn w i j=(z.n:ℤ):=by
 simp only [matchesJob,decide_eq_true_eq,PlainBatch.endpoint_eq] at fits
 obtain ⟨d,k,e,m,lk,hk,at7,c,v,x,y⟩:=fits
 obtain ⟨hd,hd',sum⟩:=ok
 rw [←d] at hd hd'
 have nd:i.degree≠2:=by omega
 have nk:nodeK i≠0:=by omega
 have hq:D7Q.interp (Q i.degree (nodeK i))=
   tab (reflectQ (i.degree-1) (rGrid (i.degree-1)) (nodeK i)):=
  massQ_eq (layers _ (by omega) (by omega)) lk (by omega)
 have hb:=loss layers _ _ hd hd' hk at7
 rw [←sum,VXJoin.scalar,←d,←k,←e,←m,←c,←v,←x,←y]
 symm
 simp only [hq,hb,total_eq,zero_add,bufferedColumn,accum,cached_pdf,centerZ]
 apply Finset.sum_congr rfl
 intro n _
 simp only [contribution,Common.minimum_eq w i hd hd',Common.threshold_eq w i j hd hd' hj,
  correction]
 simp only [F_eq,P_eq,weight,bufferedCost,charges,D7Q.cached_eq,chargeFn,bufferedProgram,bufferedRow,
  directedInt,nd,false_and,if_false,nk,cached_cdf,memoRawGrid_eq,make_lookup,entry]
 rfl
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
lemma amount_ok (layers:Layers) (w:Witness) (ps:List Args) (xs:List Job)
  (a:∀r∈ps,validates r) (b:∀z∈xs,Good z)
  (i j:Kind) (h:has w ps xs i j=true):bufferedColumn w i j=amount w ps xs i j:=by
 unfold has at h
 unfold amount
 split
 ·next ok=>
  rw [if_pos ok] at h
  exact PlainBatch.correct w ps a i j ok h
 ·next no=>
  rw [if_neg no] at h
  simp only [Bool.and_eq_true,List.any_eq_true,Region.same_eq] at h
  obtain ⟨⟨u,hu,eq⟩,he⟩:=h
  subst u
  cases f:xs.find? (matchesJob w i j) with
  | none=> simp [f] at he
  | some z=>exact job_ok layers w i j hu z (b _ (List.mem_of_find?_eq_some f)) (List.find?_some f)
end SP7.Batch
end
section
namespace SP7.VTable
lemma cert32:Accurate tab32 3 2:=
 sound tab32 3 2 all32 (by decide +kernel)
lemma cert42:Accurate tab42 4 2:=
 sound tab42 4 2 (fun i h=>(Bool.and_eq_true_iff.mp (both4 i h)).1) (by decide +kernel)
lemma cert43:Accurate tab43 4 3:=
 sound tab43 4 3 (fun i h=>(Bool.and_eq_true_iff.mp (both4 i h)).2) (by decide +kernel)
lemma cert52:Accurate tab52 5 2:=
 sound tab52 5 2 (fun i h=>(Bool.and_eq_true_iff.mp (both5 i h)).1) (by decide +kernel)
lemma cert53:Accurate tab53 5 3:=
 sound tab53 5 3 (fun i h=>(Bool.and_eq_true_iff.mp (both5 i h)).2) (by decide +kernel)
lemma cert63:Accurate tab63 6 3:=
 sound tab63 6 3 (fun i h=>(Bool.and_eq_true_iff.mp (both6 i h)).1) (by decide +kernel)
lemma cert64:Accurate tab64 6 4:=
 sound tab64 6 4 (fun i h=>(Bool.and_eq_true_iff.mp (both6 i h)).2) (by decide +kernel)
lemma cert74:Accurate tab74 7 4:=
 sound tab74 7 4 all74 (by decide +kernel)
end SP7.VTable
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open VTable
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma verified_tables:Tables:=⟨cert32,cert42,cert43,cert52,cert53,cert63,cert64,cert74⟩
end SP7.Batch
end
section
namespace D7Q.Stripe
lemma stage5:LayerCorrect 5 layer5:=by
 have h2:=higherCell_sound 5 (by decide) (by decide) layer4 stage4 grid5k2 2 3
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all5k2
 have h4:=higherCell_sound 5 (by decide) (by decide) layer4 stage4 grid5k4 4 5
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all5k4
 intro k hk hu
 interval_cases k
 ·exact funext fun n=>(rawGrid_one 5 (by decide) n).symm
 ·exact h2.1
 ·exact h2.2
 ·exact h4.1
 ·exact h4.2
lemma stage6:LayerCorrect 6 layer6:=by
 have h2:=higherCell_sound 6 (by decide) (by decide) layer5 stage5 grid6k2 2 3
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all6k2
 have h4:=higherCell_sound 6 (by decide) (by decide) layer5 stage5 grid6k4 4 5
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all6k4
 have h6:=higherCell_sound 6 (by decide) (by decide) layer5 stage5 grid6k6 6 1
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel) all6k6
 intro k hk hu
 interval_cases k
 ·exact funext fun n=>(rawGrid_one 6 (by decide) n).symm
 ·exact h2.1
 ·exact h2.2
 ·exact h4.1
 ·exact h4.2
 ·exact h6.1
end D7Q.Stripe
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 15000 in
lemma fastRow_ok {r:Nat} {w:Witness} {vs:List ℕ} {ps:List Args} {x:Family}
  (a:∀r∈ps,validates r) (b:Passed x)
  (h:fastRow r w vs ps x=true) (layers:Layers):rowTest bufferedColumn w vs=true:=by
 refine pair_combine (fastEdge r w ps x) (fastEdge r w ps x) _ ?_ _ _ h h
 intro e n ok _
 simp only [fastEdge,Bool.and_eq_true] at ok
 rw [amount_ok layers w _ _ (fun z p=>a z (List.mem_of_mem_drop p)) (fun z p=>b.pick e.1 z (List.mem_of_mem_drop p)) _ _ ok.1.1,amount_ok layers w _ _ (fun z p=>a z (List.mem_of_mem_drop p)) (fun z p=>b.pick e.2 z (List.mem_of_mem_drop p)) _ _ ok.1.2]
 exact ok.2
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open VTable
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma verified0 (h:Tables) (l:Layers):
  rowTest bufferedColumn ⟨200,2605164,0,0⟩ edgeRow0=true:=
 fastRow_ok (r:=0) VP.plain00_ok (goodJobs (jobsEnd data0) h finished0) (by decide +kernel) l
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open VTable
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma verified108 (h:Tables) (l:Layers):
  rowTest bufferedColumn ⟨680,3148787,0,0⟩ edgeRow108=true:=
 fastRow_ok (r:=0) VP.plain108_ok (goodJobs (jobsEnd data108) h finished108) (by decide +kernel) l
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open PlainBatch (Records args each)
lemma vmid (i:Fin 107) (h:Tables) (l:Layers):
  rowTest bufferedColumn (witnessAt i.val) (chargesAt i.val)=true:=
 fastRow_ok (each _ (checkedPlain i))
  (goodJobs _ h (checkedMid i)) (fittedMid i) l
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open VTable
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma closed:calculation=true:=by
 have h:=verified_tables
 have l:=layers_ok Stripe.stage5 Stripe.stage6
 rw [←bufferedCheck_eq,bufferedCheck]
 exact
  extend (verified0 h l) (
  extend (vmid 0 h l) (
  extend (vmid 1 h l) (
  extend (vmid 2 h l) (
  extend (vmid 3 h l) (
  extend (vmid 4 h l) (
  extend (vmid 5 h l) (
  extend (vmid 6 h l) (
  extend (vmid 7 h l) (
  extend (vmid 8 h l) (
  extend (vmid 9 h l) (
  extend (vmid 10 h l) (
  extend (vmid 11 h l) (
  extend (vmid 12 h l) (
  extend (vmid 13 h l) (
  extend (vmid 14 h l) (
  extend (vmid 15 h l) (
  extend (vmid 16 h l) (
  extend (vmid 17 h l) (
  extend (vmid 18 h l) (
  extend (vmid 19 h l) (
  extend (vmid 20 h l) (
  extend (vmid 21 h l) (
  extend (vmid 22 h l) (
  extend (vmid 23 h l) (
  extend (vmid 24 h l) (
  extend (vmid 25 h l) (
  extend (vmid 26 h l) (
  extend (vmid 27 h l) (
  extend (vmid 28 h l) (
  extend (vmid 29 h l) (
  extend (vmid 30 h l) (
  extend (vmid 31 h l) (
  extend (vmid 32 h l) (
  extend (vmid 33 h l) (
  extend (vmid 34 h l) (
  extend (vmid 35 h l) (
  extend (vmid 36 h l) (
  extend (vmid 37 h l) (
  extend (vmid 38 h l) (
  extend (vmid 39 h l) (
  extend (vmid 40 h l) (
  extend (vmid 41 h l) (
  extend (vmid 42 h l) (
  extend (vmid 43 h l) (
  extend (vmid 44 h l) (
  extend (vmid 45 h l) (
  extend (vmid 46 h l) (
  extend (vmid 47 h l) (
  extend (vmid 48 h l) (
  extend (vmid 49 h l) (
  extend (vmid 50 h l) (
  extend (vmid 51 h l) (
  extend (vmid 52 h l) (
  extend (vmid 53 h l) (
  extend (vmid 54 h l) (
  extend (vmid 55 h l) (
  extend (vmid 56 h l) (
  extend (vmid 57 h l) (
  extend (vmid 58 h l) (
  extend (vmid 59 h l) (
  extend (vmid 60 h l) (
  extend (vmid 61 h l) (
  extend (vmid 62 h l) (
  extend (vmid 63 h l) (
  extend (vmid 64 h l) (
  extend (vmid 65 h l) (
  extend (vmid 66 h l) (
  extend (vmid 67 h l) (
  extend (vmid 68 h l) (
  extend (vmid 69 h l) (
  extend (vmid 70 h l) (
  extend (vmid 71 h l) (
  extend (vmid 72 h l) (
  extend (vmid 73 h l) (
  extend (vmid 74 h l) (
  extend (vmid 75 h l) (
  extend (vmid 76 h l) (
  extend (vmid 77 h l) (
  extend (vmid 78 h l) (
  extend (vmid 79 h l) (
  extend (vmid 80 h l) (
  extend (vmid 81 h l) (
  extend (vmid 82 h l) (
  extend (vmid 83 h l) (
  extend (vmid 84 h l) (
  extend (vmid 85 h l) (
  extend (vmid 86 h l) (
  extend (vmid 87 h l) (
  extend (vmid 88 h l) (
  extend (vmid 89 h l) (
  extend (vmid 90 h l) (
  extend (vmid 91 h l) (
  extend (vmid 92 h l) (
  extend (vmid 93 h l) (
  extend (vmid 94 h l) (
  extend (vmid 95 h l) (
  extend (vmid 96 h l) (
  extend (vmid 97 h l) (
  extend (vmid 98 h l) (
  extend (vmid 99 h l) (
  extend (vmid 100 h l) (
  extend (vmid 101 h l) (
  extend (vmid 102 h l) (
  extend (vmid 103 h l) (
  extend (vmid 104 h l) (
  extend (vmid 105 h l) (
  extend (vmid 106 h l) (
  extend (verified108 h l) (
  (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end SP7.Batch
end

theorem OMA.solution : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  Slice.model_of_calculation SP7.Batch.closed

#oma_guard proof OMA.solution OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1
#print axioms OMA.solution
