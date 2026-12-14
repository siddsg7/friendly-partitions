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
namespace OMA.S_opg_friendly_partitions

/-- `A, Aᶜ` is a friendly partition of `G`: both classes are nonempty and every vertex has at
least as many neighbours in its own class as in the other. -/
def IsFriendlyPartition {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ v,
    ((G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A))).card ≥
      ((G.neighborFinset v).filter (fun w => ¬ (w ∈ A ↔ v ∈ A))).card
end OMA.S_opg_friendly_partitions
namespace OMA.R_opg_friendly_partitions_R2_H2_R1

open Finset OMA.S_opg_friendly_partitions

def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], N ≤ Fintype.card V → G.IsRegularOfDegree 7 →
    ∃ A : Finset V, IsFriendlyPartition G A
end OMA.R_opg_friendly_partitions_R2_H2_R1

section

/-!
Degree seven. A legal cut has no induced subgraph of minimum degree four
on either side. We measure a prefix by the sum of the degrees within
the chosen side, less four per vertex.

The first assertion is finite. On one side of a narrowest legal cut
every admissible order has a light prefix in a specified window.
The second assertion is a uniform density estimate. It gives a single
order on each side that works for all intermediate prefix lengths.
-/
namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    (¬ ∃ A : Finset V, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
    let arcs := fun (A B : Finset V) => ∑ v ∈ A, (B.filter (G.Adj v)).card
    let sparse := fun (A : Finset V) =>
      ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
    let minimum := fun (A : Finset V) => sparse A ∧ sparse Aᶜ ∧
      ∀ B, sparse B → sparse Bᶜ → arcs A Aᶜ ≤ arcs B Bᶜ
    let peels := fun (A : Finset V) (P : ℕ → Finset V) =>
      (P 0 = ∅ ∧ ∀ i, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
      ∀ i, i ≤ A.card →
        2*(arcs (P i) A : ℤ) - 7*((P i).card : ℤ) - (arcs (P i) (P i) : ℤ) ≤ -(i:ℤ)
    let weight := fun (A S : Finset V) => (arcs S A : ℤ) - 4*(S.card : ℤ)
    ∀ u : ℕ, 3 ≤ u → 5*u ≤ Fintype.card V →
      ∃ A, minimum A ∧ ∀ P, peels A P →
        ∃ i, i ≤ A.card ∧ u ≤ 6*i+8 ∧ i ≤ u+1 ∧
          2*weight A (P i)+6 ≤ 3*(i:ℤ)

def H2 : Prop :=
  ∃ T : ℕ,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
    (¬ ∃ A : Finset V, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
    let arcs := fun (A B : Finset V) => ∑ v ∈ A, (B.filter (G.Adj v)).card
    let sparse := fun (A : Finset V) =>
      ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
    let minimum := fun (A : Finset V) => sparse A ∧ sparse Aᶜ ∧
      ∀ B, sparse B → sparse Bᶜ → arcs A Aᶜ ≤ arcs B Bᶜ
    let peels := fun (A : Finset V) (P : ℕ → Finset V) =>
      (P 0 = ∅ ∧ ∀ i, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
      ∀ i, i ≤ A.card →
        2*(arcs (P i) A : ℤ) - 7*((P i).card : ℤ) - (arcs (P i) (P i) : ℤ) ≤ -(i:ℤ)
    let weight := fun (A S : Finset V) => (arcs S A : ℤ) - 4*(S.card : ℤ)
    ∀ A, minimum A → ∃ P, peels A P ∧
      ∀ i, T ≤ i → i ≤ A.card → i*T ≤ Fintype.card V →
        3*(i:ℤ) ≤ 2*weight A (P i)

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R2_H2_R1.H1 := by
  intro light dense
  obtain ⟨T, lower⟩ := dense
  let u := 6*T+8
  refine ⟨5*u + (u+1)*T, ?_⟩
  intro V _ _ G _ large reg
  by_contra bad
  have hu : 3 ≤ u := by unfold u; omega
  obtain ⟨A, hA, allP⟩ := light V G reg bad u hu (by omega)
  obtain ⟨P, hp, high⟩ := lower V G reg bad A hA
  obtain ⟨i, avail, left, right, low⟩ := allP P hp
  have enough : i*T ≤ Fintype.card V :=
    (Nat.mul_le_mul_right T right).trans (by omega)
  have opposite := high i (by unfold u at left; omega) avail enough
  omega

end OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1

end

section

/-!
The scale is t. For an ordering U of an arbitrary Y, C(U i) measures the
cost of that initial segment in the presence of W. The set K is the
maximal induced subgraph of minimum degree two. H contains its vertices
of degree at least six. E is its excess and u is the tolerance.

The graph assertion produces a predicate P on density levels in units
of one ten-thousandth. Each advance from a to b may assume two local
order bounds. Only the later levels need the charge and attachment tests.
The second assertion certifies that these advances suffice to reach 15010.
Its ordering bounds concern arbitrary regular graphs and induced sets.
-/
namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
 ∃ P : ℕ→Prop, P 0 ∧ (∀ a b c : ℕ, P a →
 let m := (a:ℚ)/10000
 let M := (b:ℚ)/10000
 let r := (c:ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
 (∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H := K.filter fun v => 6≤d v K
 let I := K \ H
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (C Y<0 → L (1773/5000*E+u/10)) ∧
 ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
 let e := M-2*x
 let B := (2-m)*x*t+2*u
 C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
 (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
 ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
 (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
 L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b) ∧
 (P 15010 →
 ∃ T : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 (¬ ∃ A, OMA.S_opg_friendly_partitions.IsFriendlyPartition G A) →
 let a := fun (S R:Finset V) => ∑ v ∈ S, (R.filter (G.Adj v)).card
 let s := fun (A:Finset V) => ∀ U ⊆ A, ¬ (U.Nonempty ∧ ∀ v ∈ U, 4 ≤ (U.filter (G.Adj v)).card)
 ∀ A, s A → s Aᶜ → (∀ B, s B → s Bᶜ → a A Aᶜ ≤ a B Bᶜ) →
 ∃ P : ℕ→Finset V, (P 0 = ∅ ∧ ∀ i < A.card, ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
 (∀ i ≤ A.card, 2*(a (P i) A:ℤ)-7*((P i).card:ℤ)-a (P i) (P i) ≤ -(i:ℤ)) ∧
 ∀ i ≤ A.card, i*T ≤ Fintype.card V → 1501/1000*(i:ℚ)-T ≤ (((a (P i) A:ℤ)-4*((P i).card:ℤ):ℤ):ℚ))

def H2 : Prop :=
 ∀ P : ℕ→Prop, P 0 → (∀ a b c : ℕ, P a →
 let m := (a:ℚ)/10000
 let M := (b:ℚ)/10000
 let r := (c:ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
 (∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H := K.filter fun v => 6≤d v K
 let I := K \ H
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (C Y<0 → L (1773/5000*E+u/10)) ∧
 ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
 let e := M-2*x
 let B := (2-m)*x*t+2*u
 C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
 (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
 ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
 (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
 L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b) → P 15010

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1.H2 := by
  rintro ⟨P, zero, step, top⟩ reach
  obtain ⟨T, high⟩ := top (reach P zero step)
  refine ⟨1000*T, ?_⟩
  intro V _ _ G _ reg bad _ _ _ _ _ A mn
  obtain ⟨P, hp, small, dense⟩ := high V G reg bad A mn.1 mn.2.1 mn.2.2
  refine ⟨P, ⟨hp, small⟩, ?_⟩
  intro i lo hi space
  have gap := dense i hi ((Nat.mul_le_mul_left i (show T ≤ 1000*T by omega)).trans space)
  have room : 1000*(T:ℚ) ≤ i := by exact_mod_cast lo
  let w := (∑ v ∈ P i, (A.filter (G.Adj v)).card : ℕ)
  change 1501/1000*(i:ℚ)-T ≤ (((w:ℤ)-4*((P i).card:ℤ):ℤ):ℚ) at gap
  have low : 3*(i:ℚ) ≤ 2*((((w:ℤ)-4*((P i).card:ℤ)):ℤ):ℚ) := by linarith only [gap,room]
  change 3*(i:ℤ) ≤ 2*((w:ℤ)-4*((P i).card:ℤ))
  exact_mod_cast low

end OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1

end

section

/-!
The first 23 advances use a common Gaussian bound. For the later 143
advances, separate the arithmetic of the schedule from the local bound
on the cost of an order. Reading from the least significant end, digit
i in base 160000 is 400 times the increase in level plus the slope in
thousandths. Levels start at 10560 in units of one ten-thousandth.
-/
namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ P : ℕ→Prop, P 0 → (∀ a b c : ℕ, P a →
 let m := (a:ℚ)/10000
 let M := (b:ℚ)/10000
 let r := (c:ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
 (∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H := K.filter fun v => 6≤d v K
 let I := K \ H
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (C Y<0 → L (1773/5000*E+u/10)) ∧
 ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
 let e := M-2*x
 let B := (2-m)*x*t+2*u
 C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
 (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
 ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
 (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
 L ((1-(D-1)*x-r*e)/D*t-2*u)) → P b) → P 10560

def H2 : Prop :=
 let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
 let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
 ∀ P : ℕ→Prop, P 10560 → (∀ i<143, P (v i) →
 let m := (v i:ℚ)/10000
 let M := (v (i+1):ℚ)/10000
 let r := ((d i%400:ℕ):ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 m<M → M<2 → 1/100≤r → r≤4/5 → 0<k → k≤D-1-2*r → 1/40≤w-2*k → 7/10≤M*w-2*k →
 P (v (i+1))) → P 15010

def H3 : Prop :=
 let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
 let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
 ∀ i<143,
 let m := (v i:ℚ)/10000
 let M := (v (i+1):ℚ)/10000
 let r := ((d i%400:ℕ):ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H := K.filter fun v => 6≤d v K
 let I := K \ H
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (C Y<0 → L (1773/5000*E+u/10)) ∧
 ∀ x z:ℚ, k/(D*D+D-1-2*r)≤x → x≤k/w → 0≤z → z≤2 →
 let e := M-2*x
 let B := (2-m)*x*t+2*u
 C Y ≤ -(r*e+2*z)*t+u → E≤(e+z)*t+2*u →
 (132/125 ≤ m → (∀ v∈Y, 4≤d v A+d v W) ∧
 ((K.filter fun v => 0<d v (Y \ K)).card:ℚ)≤B ∧
 (a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ))≤B-(1-x)*t/2+u) →
 L ((1-(D-1)*x-r*e)/D*t-2*u)

theorem main : H1 → H2 → H3 → OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro early schedule localBound P zero step
  let d := fun i : ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
  let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
  refine schedule P (early P zero step) ?_
  intro i hi atI _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  exact step (v i) (v (i+1)) (d i%400) atI h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (localBound i hi)

end OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1

end

section

/-!
H1 supplies an ordering for negative total cost. H2 transfers four
corner estimates to every point of a rectangle and absorbs the errors.
H3 supplies one ordering when each vertex has sufficient charge. Its
coefficients can vary with the prefix but must work for all 143 rows.
The digits encode the same successive increases and slopes as the parent.
-/
namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
 ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 let L := fun q => ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧ ∀ i≤Y.card, C (U i)≤q
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (C Y<0 → L (1773/5000*E+u/10))

def H2 : Prop :=
 ∀ m M r x z t N E F H p q f g : ℚ,
 let D := 5-2*m
 let k := 1-r*M
 let l := k/(D*D+D-1-2*r)
 let h := k/(D-2*r)
 let e := fun y => M-2*y
 let b := fun y => (2-m)*y
 let J := fun y => (1-(D-1)*y-r*e y)/D
 let u := t/1000000
 l ≤ x → x ≤ h → 0 ≤ z → z ≤ 2 → 0 ≤ t →
 N ≤ -(r*e x+2*z)*t+u → E ≤ (e x+z)*t+2*u →
 F ≤ b x*t+2*u → H ≤ b x*t+2*u-(1-x)*t/2+u →
 0 ≤ p → 0 ≤ q → 0 ≤ f → 0 ≤ g → p+q+f+g ≤ 2 →
 (∀ y ∈ [l,h], ∀ s ∈ [(0:ℚ),2],
   -p*(r*e y+2*s)+q*(e y+s)+f*b y+g*(b y-(1-y)/2)+82/100000 ≤ J y) →
 p*N+q*E+f*F+g*H+810*u ≤ J x*t-2*u

def H3 : Prop :=
 ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H := K.filter fun v => 6≤d v K
 let I := K \ H
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (∀ v∈Y, 4≤d v A+d v W) →
 ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧
 ∀ j≤Y.card, ∃ p q f g:ℚ, 0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧
 C (U j)≤p*C Y+q*E+f*(K.filter fun v => 0<d v (Y \ K)).card+
 g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ)))+810*u ∧
 let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
 let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
 ∀ i<143,
 let m := (v i:ℚ)/10000
 let M := (v (i+1):ℚ)/10000
 let r := ((d i%400:ℕ):ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 ∀ x∈[k/(D*D+D-1-2*r),k/w], ∀ z∈[(0:ℚ),2],
 let e := M-2*x
 let y := (2-m)*x
 (-p)*(r*e+2*z)+q*(e+z)+f*y+g*(y-(1-x)/2)+82/100000 ≤ (1-(D-1)*x-r*e)/D

theorem main : H1 → H2 → H3 → OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro ordinary transfer support i hi m M r D k w
  obtain ⟨T,base⟩ := ordinary
  obtain ⟨B,order⟩ := support
  refine ⟨T+B,?_⟩
  intro V _ _ G _ reg d a A Y W sub opp t size small C L K ky deg closed H I E u
  constructor
  · exact base V G reg A Y W sub opp t (by omega) small K ky deg closed
  intro x z xl xh zl zh e b charge excess extra
  have lower : (132:ℚ)/125 ≤
      ((10560 + ∑ j ∈ Finset.range i, ((606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150:ℕ)/160000^j%160000)/400 : ℕ):ℚ)/10000 := by
    have bound (s : ℕ) : (132:ℚ)/125 ≤ ((10560+s:ℕ):ℚ)/10000 := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℚ) s]
    exact bound _
  obtain ⟨costs,flags,high⟩ := extra lower
  obtain ⟨U,hU,control⟩ := order V G reg A Y W sub opp t (by omega) small K ky deg closed costs
  refine ⟨U,hU,?_⟩
  intro j hj
  obtain ⟨p,q,f,g,hp,hq,hf,hg,bd,upper,test⟩ := control j hj
  exact upper.trans (transfer m M r x z t _ _ _ _ p q f g xl xh zl zh
    (Nat.cast_nonneg t) charge excess flags high hp hq hf hg bd (test i hi))

end OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

end

section

/-!
Nine supporting planes suffice in the middle range. Two simpler bounds
cover the tails. H1 checks their consequences for the entire schedule.
H2 asks for one order with coefficients in this fixed region, without
referring to any level, slope, or endpoint of the schedule.
-/
namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
 ∀ p q f g:ℚ, 0≤p → 0≤f → 0≤g → ((q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d) ∨
 (f=0 ∧ g=0 ∧ ((p≤1/5 ∧ q-4/5*p≤9/100 ∧ q-2*p≤4/1000) ∨
  (68/100≤p ∧ q≤319/1000)))) →
 let d := fun i:ℕ => 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000
 let v:ℕ→ℕ := fun i => 10560 + ∑ j ∈ Finset.range i, d j/400
 ∀ i<143,
 let m := (v i:ℚ)/10000
 let M := (v (i+1):ℚ)/10000
 let r := ((d i%400:ℕ):ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 ∀ x∈[k/(D*D+D-1-2*r),k/w], ∀ z∈[(0:ℚ),2],
 let e := M-2*x
 let y := (2-m)*x
 (-p)*(r*e+2*z)+q*(e+z)+f*y+g*(y-(1-x)/2)+82/100000 ≤ (1-(D-1)*x-r*e)/D

def H2 : Prop :=
 ∃ T : ℕ, ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
 [DecidableRel G.Adj], G.IsRegularOfDegree 7 →
 let d := fun x (S:Finset V) => (S.filter (G.Adj x)).card
 let a := fun (S:Finset V) R => ∑ v ∈ S, d v R
 ∀ A Y W:Finset V, Y⊆A → W⊆Aᶜ → ∀ t ≥ T, Y.card≤t →
 let C := fun (S:Finset V) => ((2*(a S A:ℤ)-7*(S.card:ℤ)-a S S:ℤ):ℚ)+2*(a S W:ℚ)
 ∀ K⊆Y, (∀ v∈K, 2≤d v K) → (∀ S⊆Y, (∀ v∈S, 2≤d v S) → S⊆K) →
 let H := K.filter fun v => 6≤d v K
 let I := K \ H
 let E := (((a K K:ℤ)-2*K.card:ℤ):ℚ)/2
 let u := (t:ℚ)/1000000
 (∀ v∈Y, 4≤d v A+d v W) →
 ∃ U:ℕ→Finset V, (U 0=∅ ∧ ∀ i<Y.card, ∃ v∈Y, v∉U i ∧ U (i+1)=insert v (U i)) ∧
 ∀ j≤Y.card, ∃ p q f g:ℚ, 0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧
 C (U j)≤p*C Y+q*E+f*(K.filter fun v => 0<d v (Y \ K)).card+
 g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I, ((d v I:ℚ)/2-d v I/(d v K:ℚ)))+810*u ∧
 ((q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d) ∨
 (f=0 ∧ g=0 ∧ ((p≤1/5 ∧ q-4/5*p≤9/100 ∧ q-2*p≤4/1000) ∨
  (68/100≤p ∧ q≤319/1000))))

theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro estimates orders
  obtain ⟨T,base⟩ := orders
  refine ⟨T,?_⟩
  intro V _ _ G _ reg d a A Y W sub opp t big small C K ky deg closed H I E u positive
  obtain ⟨S,chain,control⟩ := base V G reg A Y W sub opp t big small K ky deg closed positive
  refine ⟨S,chain,?_⟩
  intro j hj
  obtain ⟨p,q,f,g,hp,hq,hf,hg,bd,upper,test⟩ := control j hj
  exact ⟨p,q,f,g,hp,hq,hf,hg,bd,upper,estimates p q f g hp hf hg test⟩

end OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

end

section

/-!
H1 is an estimate on independent normal variables indexed by the spokes
of a single star. The 17 triples record degree, level and flag. Each
direction has a charge D. Opposite charges obey a common bound and their
outgoing sum bounds the expected cost of the star.

H2 transfers any family of coefficients that covers the two tails and
admits such charges at the 109 interior knots to one order of the graph.
It has no dependence on the nine planes selected in H1.
-/
open MeasureTheory ProbabilityTheory Real
namespace OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,(0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧ q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d)∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r)

def H2 : Prop :=
∀P:ℚ→ℚ→ℚ→ℚ→Prop,
(∀p q:ℚ,0≤p→p≤1→0≤q→(p≤1/5∧q≤4*p/5+9/100∧q≤2*p+1/250∨68/100≤p∧q≤319/1000)→P p q 0 0)→
(let T:=ℕ×ℕ×ℕ
let K:List T:=[(2,0,0),(2,1,0),(3,0,0),(3,1,0),(4,0,0),(4,1,0),(4,2,0),(5,1,0),(5,2,0),(6,2,0),(6,3,0),(7,3,0),(2,0,1),(3,0,1),(4,0,1),(5,0,1),(6,0,1)]
let d:=fun i:T=>(i.1:ℝ)
let l:=fun i:T=>i.2.1
let b:=fun i:T=>i.2.2
let μ:=gaussianReal 0 1
∀n:ℕ,200≤n→n≤680→(n<280∧n%2=0∨280≤n∧n%6=4∨n∈[674,680])→
let p:ℚ:=(n:ℚ)/1000
let a:=fun i:T=>if b i=1 then 0 else match i.1,l i with
|2,0=>140|3,0|4,0=>50|4,1|5,1=>40|6,2=>30|_,_=>0
let u:=fun i=>((a i*min 160 (min (2*(n-200)) (680-n)):ℕ):ℚ)/160000
let s:=fun i:T=>if i.1=2 then 0 else (2*(l i:ℝ)+1-d i)*u i/d i
let h:=fun i:T=>if 6≤ i.1 then (1:ℝ) else 0
∃q f g:ℚ,P p q f g∧
∃D:T→T→ℝ,
(∀i∈K,∀j∈K,let w:=1-1/d i-1/d j;
 D i j+D j i+s i+s j≤(q:ℝ)*w+(f:ℝ)*(b i/d i+b j/d j)+(g:ℝ)*(h i*h j-7/2*(h i/d i+h j/d j)-69/100*(1-h i)*(1-h j)*w)+153/1000000)∧
∀i∈K,∀(I:Type) [Fintype I] [DecidableEq I],Fintype.card I=i.1→∀j:I→T,(∀r,j r∈K)→
let k:=if b i=1∧5≤ i.1 then i.1-3 else if l i=0 then 0 else l i+1
(∫x:(I→ℝ),if cdf μ (∑r,x r/√(d i))≤((p+(if i.1=2 then 0 else u i):ℚ):ℝ) then
 d i-max (k:ℝ) (∑r,let z:=d (j r);
 if cdf μ (∑t,√(if t=r then (z-1)/z else 1/(z*(d i-1)))*x t)≤((p+u (j r):ℚ):ℝ) then 1 else 0)
 else 0 ∂Measure.pi (fun _=>μ))≤∑r,D i (j r))→
∃T:ℕ,∀(V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V)
[DecidableRel G.Adj],G.IsRegularOfDegree 7→
let d:=fun x (S:Finset V)=>(S.filter (G.Adj x)).card
let a:=fun (S:Finset V) R=>∑v∈S,d v R
∀A Y W:Finset V,Y⊆A→W⊆Aᶜ→∀t≥T,Y.card≤t→
let C:=fun (S:Finset V)=>2*(a S A:ℚ)-7*S.card-a S S+2*a S W
∀K⊆Y,(∀v∈K,2≤d v K)→(∀S⊆Y,(∀v∈S,2≤d v S)→S⊆K)→
let H:=K.filter fun v=>6≤d v K
let I:=K \ H
let E:=((a K K:ℚ)-2*K.card)/2
(∀v∈Y,4≤d v A+d v W)→
∃U:ℕ→Finset V,(U 0=∅∧∀i<Y.card,∃v∈Y,v∉U i∧U (i+1)=insert v (U i))∧
∀j≤Y.card,∃p q f g:ℚ,P p q f g∧
C (U j)≤p*C Y+q*E+f*(K.filter fun v=>0<d v (Y \ K)).card+
g*((a H H:ℚ)/2-7/2*H.card-69/100*∑v∈I,((d v I:ℚ)/2-d v I/(d v K:ℚ)))+81*(t:ℚ)/100000

section
set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro nodes transfer
  let P := fun p q f g : ℚ => 0≤p ∧ 0≤q ∧ 0≤f ∧ 0≤g ∧ p+q+f+g≤2 ∧
    ((q≤2*p ∧ ∀ v ∈ ([(399,615,23,1818),(184,614,11,2701),(311,32,219,1985),(208,20,7,2405),(120,41,327,2765),(193,12,467,2416),(333,542,190,2019),(28,95,274,3229),(0,560,0,3580)]:List (ℚ×ℚ×ℚ×ℚ)),
   let (a,b,c,d) := v
   10000*q+10*b*f≤10*a*p+10*c*g+d) ∨
 (f=0 ∧ g=0 ∧ ((p≤1/5 ∧ q-4/5*p≤9/100 ∧ q-2*p≤4/1000) ∨
  (68/100≤p ∧ q≤319/1000))))
  have tail : ∀p q:ℚ,0≤p→p≤1→0≤q→(p≤1/5∧q≤4*p/5+9/100∧q≤2*p+1/250∨68/100≤p∧q≤319/1000)→P p q 0 0 := by
    intro p q hp up hq h
    refine ⟨hp,hq,le_rfl,le_rfl,?_,Or.inr ⟨rfl,rfl,?_⟩⟩
    · rcases h with ⟨a,b,c⟩|⟨a,b⟩ <;> linarith
    · rcases h with ⟨a,b,c⟩|⟨a,b⟩
      · exact Or.inl ⟨a,by linarith,by linarith⟩
      · exact Or.inr ⟨a,b⟩
  have graph := transfer P tail
  specialize graph (by
    intro T K d l b μ n lo hi grid p a u s h
    obtain ⟨q,f,g,⟨hp,hq,hf,hg,bd,test⟩,stars⟩ := nodes n lo hi grid
    exact ⟨q,f,g,⟨hp,hq,hf,hg,bd,Or.inl test⟩,stars⟩)
  obtain ⟨T,order⟩ := graph
  refine ⟨T,?_⟩
  intro V _ _ G _ reg d a A Y W sub opp t big small C K ky deg closed H I E u positive
  obtain ⟨S,chain,control⟩ := order V G reg A Y W sub opp t big small K ky deg closed positive
  refine ⟨S,chain,?_⟩
  intro j hj
  obtain ⟨p,q,f,g,⟨hp,hq,hf,hg,bd,test⟩,upper⟩ := control j hj
  refine ⟨p,q,f,g,hp,hq,hf,hg,bd,?_,test⟩
  unfold C E u
  push_cast
  change 2*(a (S j) A:ℚ)-7*(S j).card-a (S j) (S j)+2*a (S j) W ≤
    p*(2*(a Y A:ℚ)-7*Y.card-a Y Y+2*a Y W)+q*(((a K K:ℚ)-2*K.card)/2)+
      f*(K.filter fun v=>0<d v (Y \ K)).card+
      g*((a H H:ℚ)/2-7/2*H.card-69/100*∑ v∈I,((d v I:ℚ)/2-d v I/(d v K:ℚ)))+
      81*(t:ℚ)/100000 at upper
  linarith only [upper]
end

end OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

end
