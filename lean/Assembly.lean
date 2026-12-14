import GuardFull
import TransferLocal
import Envelope
import Basis
import LocalGraph

section

theorem PrefixEstimates.region : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.main OMA.solution TransferProof.graphTransfer
#print axioms PrefixEstimates.region

end

section
namespace LevelSchedule

def digit (i : ℕ) : ℕ := 606838401936385535907644377108201730764047429718351904303314621838724021008776086814136931180434053476043967700577531807402356343082750517411261756374431021750053516703125288782186357248925296123694858600805345208735650407968751428855552842119580685909037094068341315876248138953816887477803592450595616845366070880794846241288714529251495380247635586643493883648514880589932071912070351947084856189121541761071271708427138410144403201257495032311764398566449906191340718134573348038259584426820347154396086511933517930557856078090185339819868207450960054560516527313394751146576070800227788599312807468301284423722365993399202627498397326929524471205529030682162022519960813431938170788635064043695613933856954758131428324967830649582456057150/160000^i%160000

def level (i : ℕ) : ℕ := 10560 + ∑ j ∈ Finset.range i, digit j/400

def tab (i : ℕ) : ℕ := ([10560,10702,10827,10938,11038,11130,11215,11296,11374,11450,11524,11598,11672,11747,11824,11903,11983,12067,12147,12223,12297,12370,12434,12489,12537,12579,12617,12651,12682,12710,12735,12758,12779,12798,12816,12832,12847,12861,12874,12886,12898,12909,12919,12929,12938,12947,12955,12963,12970,12977,12984,12990,12996,13002,13008,13013,13018,13023,13028,13033,13038,13043,13047,13051,13055,13059,13063,13067,13071,13075,13079,13083,13087,13091,13095,13099,13103,13107,13111,13115,13119,13123,13127,13131,13135,13139,13143,13147,13151,13155,13159,13163,13167,13171,13175,13179,13183,13187,13191,13195,13199,13204,13209,13214,13219,13224,13229,13234,13240,13246,13252,13258,13265,13272,13279,13287,13295,13304,13313,13323,13333,13344,13356,13369,13383,13398,13414,13432,13452,13474,13499,13527,13559,13596,13639,13690,13752,13828,13924,14049,14219,14464,14853,15010] : List ℕ).getD i 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem recurrence :
    (List.range 143).all (fun i => decide (tab i + digit i / 400 = tab (i+1))) = true := by
  decide +kernel

theorem read (i : ℕ) (hi : i ≤ 143) : level i = tab i := by
  induction i with
  | zero => simp only [level, Finset.range_zero, Finset.sum_empty, Nat.add_zero]; rfl
  | succ i prev =>
    have hh : i < 143 := hi
    have step : tab i + digit i / 400 = tab (i+1) := of_decide_eq_true
      (List.all_eq_true.mp recurrence i (List.mem_range.mpr hh))
    rw [← step,← prev hh.le]
    unfold level
    rw [Finset.sum_range_succ,Nat.add_assoc]

def Eligible (i : ℕ) : Prop :=
 let m := (tab i:ℚ)/10000
 let M := (tab (i+1):ℚ)/10000
 let r := ((digit i%400:ℕ):ℚ)/1000
 let D := 5-2*m
 let k := 1-r*M
 let w := D-2*r
 m<M ∧ M<2 ∧ 1/100≤r ∧ r≤4/5 ∧ 0<k ∧ k≤D-1-2*r ∧ 1/40≤w-2*k ∧ 7/10≤M*w-2*k

instance (i : ℕ) : Decidable (Eligible i) := by
  unfold Eligible
  dsimp only
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked : (List.range 143).all (fun i => decide (Eligible i)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem last_level : tab 143 = 15010 := by decide +kernel

end LevelSchedule
open LevelSchedule

set_option maxHeartbeats 1100000 in
theorem schedule : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro P base step
  have reach (i : ℕ) (hi : i ≤ 143) : P (level i) := by
    induction i with
    | zero => simpa [LevelSchedule.level] using base
    | succ i prev =>
      have lt : i < 143 := hi
      have ok : Eligible i := of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range.mpr lt))
      unfold Eligible at ok
      rw [← LevelSchedule.read i lt.le, ← LevelSchedule.read (i+1) hi] at ok
      obtain ⟨a,b,c,e,f,g,h,k⟩ := ok
      exact step i lt (prev lt.le) a b c e f g h k
  rw [← last_level, ← LevelSchedule.read 143 le_rfl]
  exact reach 143 le_rfl



theorem PrefixEstimates.support : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.main PrefixEstimates.envelope PrefixEstimates.region
#print axioms PrefixEstimates.envelope
#print axioms PrefixEstimates.support

end

section
namespace PrefixEstimates
private theorem affine_segment {x l h : ℚ} (P : ℚ → ℚ) (xl : l ≤ x) (xh : x ≤ h)
    (el : P l ≤ 0) (eh : P h ≤ 0)
    (linear : (h-l)*P x = (h-x)*P l+(x-l)*P h) : P x ≤ 0 := by
  rcases (xl.trans xh).eq_or_lt with e | lt
  · have hx : x = l := by linarith
    rwa [hx]
  exact nonpos_of_mul_nonpos_right (linear.le.trans (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xh) el)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xl) eh))) (sub_pos.mpr lt)

set_option maxHeartbeats 2000000 in
theorem scalar : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro m M r x z t N E F H p q f g D k l h e b J u xl xh zl zh ht charge ex flags high np nq nf ng bd corner
  let R := fun y s : ℚ => -p*(r*e y+2*s)+q*(e y+s)+f*b y+g*(b y-(1-y)/2)+82/100000-J y
  have column (y : ℚ) (hy : y ∈ [l,h]) : R y z ≤ 0 := by
    apply affine_segment (R y) zl zh
    · exact sub_nonpos.mpr (corner y hy 0 (by simp))
    · exact sub_nonpos.mpr (corner y hy 2 (by simp))
    · unfold R
      ring
  have estimate : R x z ≤ 0 := by
    apply affine_segment (fun y => R y z) xl xh (column l (by simp)) (column h (by simp))
    unfold R J b e
    ring
  have scaled := mul_nonpos_of_nonpos_of_nonneg estimate ht
  unfold R at scaled
  have hu : 0 ≤ u := div_nonneg ht (by norm_num)
  have err := mul_le_mul_of_nonneg_right bd hu
  have cn := mul_le_mul_of_nonneg_left charge np
  have ce := mul_le_mul_of_nonneg_left ex nq
  have cf := mul_le_mul_of_nonneg_left flags nf
  have ch := mul_le_mul_of_nonneg_left high ng
  have pn := mul_nonneg np hu
  have qn := mul_nonneg nq hu
  have fn := mul_nonneg nf hu
  unfold u at cn ce cf ch err pn qn fn ⊢
  linarith only [scaled,cn,ce,cf,ch,err,pn,qn,fn,ht]

theorem peak : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1.H3 :=
  OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.main negative scalar support

theorem stages : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1.main initial schedule peak

end PrefixEstimates
#print axioms PrefixEstimates.peak
#print axioms PrefixEstimates.stages

end

section

namespace PrefixEstimates

theorem high : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1.H2 :=
  OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1.main Assembled.graphPart stages

#oma_guard proof PrefixEstimates.high OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1.H2
#print axioms high
end PrefixEstimates

-- The finite proof uses its own name because the independent step files
-- must each call their public theorem OMA.solution.

/-! Finite obstruction by interleaving two peeling orders. -/
namespace SevenPrefixProof
section SimpleGraphs

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/- The degree count and peeling lemmas below are adapted from the
   earlier SmallCore.lean in this project. The present file is standalone. -/
def into (x : V) (B : Finset V) : ℕ := (B.filter (G.Adj x)).card
def arcs (A B : Finset V) : ℕ := ∑ x ∈ A, into G x B

theorem into_eq (x : V) (B : Finset V) :
    into G x B = ((G.neighborFinset x).filter (· ∈ B)).card := by
  unfold into
  congr 1
  ext v
  simp [and_comm]

omit [Fintype V] [DecidableEq V] in
theorem arcs_comm (A B : Finset V) : arcs G A B = arcs G B A := by
  classical
  have h (v : V) (T : Finset V) :
      into G v T = ∑ w ∈ T, (if G.Adj v w then 1 else 0 : ℕ) := by
    simp [into]
  simp only [arcs, h]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  by_cases adj : G.Adj w v
  · simp [adj, adj.symm]
  · have reverse : ¬ G.Adj v w := fun h => adj h.symm
    simp [adj,reverse]

omit [Fintype V] in
theorem into_insert (x y : V) (B : Finset V) (hy : y ∉ B) :
    into G x (insert y B) = into G x B + if G.Adj x y then 1 else 0 := by
  classical
  by_cases hadj : G.Adj x y <;> simp [into, filter_insert, hadj, hy]

omit [Fintype V] in
theorem erase_arcs (B : Finset V) {v : V} (hv : v ∈ B) :
    arcs G B B = arcs G (B.erase v) (B.erase v) + 2 * into G v B := by
  classical
  let T := B.erase v
  have hn : v ∉ T := notMem_erase _ _
  have ins : insert v T = B := insert_erase hv
  have left (P : Finset V) : arcs G B P = into G v P + arcs G T P := by
    rw [← ins]
    exact sum_insert hn
  have right : arcs G T B = into G v T + arcs G T T := by
    rw [arcs_comm G T B, left T]
  have deg : into G v B = into G v T := by
    rw [← ins, into_insert G _ _ _ hn]; simp
  change arcs G B B = arcs G T T + 2 * into G v B
  rw [left B, right, deg]
  omega

omit [Fintype V] [DecidableEq V] in
theorem into_lt (A : Finset V) {v : V} (hv : v ∈ A) : into G v A < A.card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _, ?_⟩
  intro eq
  have contained : v ∈ A.filter (G.Adj v) := eq.symm ▸ hv
  exact G.loopless.irrefl v (mem_filter.mp contained).2

omit [Fintype V] in
/-- With no 4-core, at most 3b-6 undirected edges remain on b ≥ 3 vertices. -/
theorem degenerate_bound (B : Finset V) (large : 3 ≤ B.card)
    (noCore : ∀ U ⊆ B, U.Nonempty → ∃ v ∈ U, into G v U ≤ 3) :
    arcs G B B + 12 ≤ 6 * B.card := by
  classical
  induction B using Finset.strongInductionOn
  rename_i B ih
  by_cases small : B.card = 3
  · have bound : arcs G B B ≤ ∑ _v ∈ B, (2:ℕ) := by
      apply sum_le_sum
      intro v hv
      have := into_lt G B hv
      omega
    simp [small] at bound
    omega
  · have nonempty : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv,low⟩ := noCore B (Subset.rfl) nonempty
    have size := card_erase_of_mem hv
    have prev := ih (B.erase v) (erase_ssubset hv) (by omega)
      (fun U hU ne => noCore U (hU.trans (erase_subset _ _)) ne)
    rw [erase_arcs G B hv]
    omega

theorem split_arcs (A B : Finset V) (reg : G.IsRegularOfDegree 7) :
    arcs G A B + arcs G A Bᶜ = 7 * A.card := by
  classical
  unfold arcs
  rw [← sum_add_distrib]
  have per (v : V) : into G v B + into G v Bᶜ = 7 := by
    simp only [into_eq,mem_compl]
    rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, reg v]
  simp [per,Nat.mul_comm]

def IsCore (A : Finset V) : Prop :=
  A.Nonempty ∧ ∀ v ∈ A, 4 ≤ into G v A

/-- In a seven-regular graph this says precisely that every vertex has
at least as many neighbors on its own nonempty side as on the other. -/
def Friendly (A : Finset V) : Prop := IsCore G A ∧ IsCore G Aᶜ

omit [Fintype V] [DecidableEq V] in
theorem into_mono (x : V) {A B : Finset V} (h : A ⊆ B) :
    into G x A ≤ into G x B :=
  card_le_card (filter_subset_filter _ h)

theorem degree_split (reg : G.IsRegularOfDegree 7) (x : V) (A : Finset V) :
    into G x A + into G x Aᶜ = 7 := by
  classical
  simp only [into_eq, mem_compl]
  rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, reg x]

/-- Extend disjoint cores by maximizing the first core subject to
avoiding the second. The remaining vertices form another core. -/
theorem extend_cores (reg : G.IsRegularOfDegree 7) (U W : Finset V)
    (cu : IsCore G U) (cw : IsCore G W) (hd : Disjoint U W) :
    ∃ A : Finset V, Friendly G A := by
  classical
  let choices := (univ : Finset (Finset V)).filter
    (fun A => U ⊆ A ∧ Disjoint A W ∧ IsCore G A)
  have hU : U ∈ choices := by simp [choices, hd, cu]
  obtain ⟨A,hA,hmax⟩ := choices.exists_max_image Finset.card ⟨U,hU⟩
  obtain ⟨hUA,hAW,cA⟩ := (mem_filter.mp hA).2
  have rest : W ⊆ Aᶜ := by
    intro x hx
    exact mem_compl.mpr (fun ha => disjoint_left.mp hAW ha hx)
  refine ⟨A,cA,cw.1.mono rest,?_⟩
  intro x hx
  by_cases hW : x ∈ W
  · exact (cw.2 x hW).trans (into_mono G x rest)
  by_contra fail
  have low := degree_split G reg x A
  have four : 4 ≤ into G x A := by omega
  have ext : insert x A ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,hUA.trans (subset_insert _ _),?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro y hy hw
      rcases mem_insert.mp hy with rfl | ha
      · exact hW hw
      · exact disjoint_left.mp hAW ha hw
    · exact ⟨x,mem_insert_self _ _⟩
    · intro y hy
      apply le_trans _ (into_mono G y (subset_insert x A))
      rcases mem_insert.mp hy with rfl | ha
      · exact four
      · exact cA.2 y ha
  have larger := hmax (insert x A) ext
  rw [card_insert_of_notMem (mem_compl.mp hx)] at larger
  omega

/-- A single core U with 4|U| < n+12 already suffices. -/
theorem small_core (reg : G.IsRegularOfDegree 7) (U : Finset V)
    (cu : IsCore G U) (small : 4*U.card < Fintype.card V+12) :
    ∃ A : Finset V, Friendly G A := by
  classical
  obtain ⟨u,hu⟩ := cu.1
  have minSize := into_lt G U hu
  have udeg := cu.2 u hu
  have nU : U.card ≤ Fintype.card V := card_le_univ _
  have compSize := card_compl U
  have large : 3 ≤ Uᶜ.card := by omega
  have density : 4*U.card ≤ arcs G U U := by
    calc
      _ = ∑ _v ∈ U, (4:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum cu.2
  by_contra fail
  have noCore : ∀ W ⊆ Uᶜ, W.Nonempty → ∃ v ∈ W, into G v W ≤ 3 := by
    intro W hW neW
    by_contra! minW
    apply fail
    apply extend_cores G reg U W cu ⟨neW,?_⟩
    · exact disjoint_left.mpr (fun _ hx hxW => mem_compl.mp (hW hxW) hx)
    · intro x hx
      have := minW x hx
      omega
  have sparse := degenerate_bound G Uᶜ large noCore
  have left := split_arcs G U U reg
  have right := split_arcs G Uᶜ U reg
  rw [arcs_comm G Uᶜ U] at right
  omega

theorem dense_small_set (reg : G.IsRegularOfDegree 7) (S : Finset V)
    (small : 4*S.card < Fintype.card V+12)
    (large : 3 ≤ S.card) (dense : 6*S.card < arcs G S S+12) :
    ∃ A : Finset V, Friendly G A := by
  by_contra fail
  have peel : ∀ U ⊆ S, U.Nonempty → ∃ v ∈ U, into G v U ≤ 3 := by
    intro U hU neU
    by_contra! minU
    have size := card_le_card hU
    apply fail
    apply small_core G reg U ⟨neU,?_⟩ (by omega)
    intro x hx
    have := minU x hx
    omega
  have := degenerate_bound G S large peel
  omega

omit [Fintype V] in
theorem union_arcs (P Q : Finset V) (disjoint : Disjoint P Q) :
    arcs G (P ∪ Q) (P ∪ Q) = arcs G P P + arcs G Q Q + 2*arcs G P Q := by
  have split (B : Finset V) : arcs G (P ∪ Q) B = arcs G P B + arcs G Q B :=
    sum_union disjoint
  rw [split,arcs_comm G P (P ∪ Q),arcs_comm G Q (P ∪ Q),split,split,arcs_comm G Q P]
  omega

/-- For arbitrary disjoint moved prefixes P,Q in a seven-regular graph,
the displayed edge and weight bounds yield a friendly partition. The
weight sum may fall short of 1.5 times total size by strictly less than
six. In particular an eventually strict asymptotic bound suffices. -/
theorem friendly_from_prefixes (reg : G.IsRegularOfDegree 7)
    (P Q : Finset V) (disjoint : Disjoint P Q)
    (large : 3 ≤ P.card+Q.card)
    (small : 4*(P.card+Q.card) < Fintype.card V+12)
    (wp wq dp dq : ℤ)
    (weights : 3*((P.card:ℤ)+Q.card) < 2*(wp+wq)+12)
    (prefixP : 2*((P.card:ℤ)+wp+dp) ≤ (arcs G P P:ℤ))
    (prefixQ : 2*((Q.card:ℤ)+wq+dq) ≤ (arcs G Q Q:ℤ))
    (cross : (P.card:ℤ)+Q.card+2*dp+2*dq ≤ 2*(arcs G P Q:ℤ))
    (nonnegative : 0 ≤ dp+dq) :
    ∃ A : Finset V, Friendly G A := by
  have size := card_union_of_disjoint disjoint
  apply dense_small_set G reg (P ∪ Q) (by omega) (by omega)
  rw [union_arcs G P Q disjoint]
  omega

end SimpleGraphs

section LegalCuts

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Coreless (A : Finset V) : Prop := ∀ U ⊆ A, ¬ IsCore G U

omit [Fintype V] [DecidableEq V] in
theorem coreless_mono {A B : Finset V} (ha : Coreless G A) (h : B ⊆ A) :
    Coreless G B :=
  fun U hU => ha U (hU.trans h)

/-- Cores sharing x must have a second common vertex adjacent to x. -/
theorem shared_neighbor (reg : G.IsRegularOfDegree 7)
    {U W : Finset V} (cu : IsCore G U) (cw : IsCore G W)
    {x : V} (xu : x ∈ U) (xw : x ∈ W) :
    ∃ y, y ∈ U ∧ y ∈ W ∧ G.Adj x y := by
  by_contra fail
  let I := U.filter (G.Adj x)
  let J := W.filter (G.Adj x)
  have dis : Disjoint I J := by
    apply disjoint_left.mpr
    intro y hy hz
    exact fail ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hz).1,(mem_filter.mp hy).2⟩
  have inside : I ∪ J ⊆ G.neighborFinset x := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_union.mp hy with a | a <;> exact (mem_filter.mp a).2
  have size := card_le_card inside
  rw [card_union_of_disjoint dis, SimpleGraph.card_neighborFinset_eq_degree, reg x] at size
  have iu : 4 ≤ I.card := cu.2 x xu
  have iw : 4 ≤ J.card := cw.2 x xw
  omega

/-- Two cores in an exception, with only u and v as possible common
vertices, must contain both, and uv is an edge. -/
theorem two_heads (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {U W : Finset V} (cu : IsCore G U) (cw : IsCore G W)
    {u v : V} (heads : ∀ x ∈ U, x ∈ W → x=u ∨ x=v) :
    u ∈ U ∧ u ∈ W ∧ v ∈ U ∧ v ∈ W ∧ G.Adj u v := by
  have intersect : ∃ x ∈ U, x ∈ W := by
    by_contra f
    apply exc
    apply extend_cores G reg U W cu cw
    exact disjoint_left.mpr (fun x hx hw => f ⟨x,hx,hw⟩)
  obtain ⟨x,hx,hx'⟩ := intersect
  obtain ⟨y,hy,hy',adj⟩ := shared_neighbor G reg cu cw hx hx'
  have neq := adj.ne
  rcases heads x hx hx' with rfl | rfl
  · rcases heads y hy hy' with h | h
    · exact (neq h.symm).elim
    · subst v
      exact ⟨hx,hx',hy,hy',adj⟩
  · rcases heads y hy hy' with h | h
    · subst u
      exact ⟨hy,hy',hx,hx',adj.symm⟩
    · exact (neq h.symm).elim

theorem enlarged_cores (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {A B U W : Finset V} (dis : Disjoint A B)
    {u v : V} (left : U ⊆ insert v A) (right : W ⊆ insert u B)
    (cu : IsCore G U) (cw : IsCore G W) :
    u ∈ U ∧ u ∈ W ∧ v ∈ U ∧ v ∈ W ∧ G.Adj u v := by
  apply two_heads G reg exc cu cw
  intro x hx hw
  rcases mem_insert.mp (left hx) with a | a
  · exact Or.inr a
  rcases mem_insert.mp (right hw) with b | b
  · exact Or.inl b
  exact (disjoint_left.mp dis a b).elim

omit [Fintype V] [DecidableEq V] in
theorem core_witness {A : Finset V} (fail : ¬ Coreless G A) :
    ∃ U ⊆ A, IsCore G U := by
  by_contra f
  exact fail (fun U h c => f ⟨U,h,c⟩)

/-- Either head can move alone, or exchanging both is legal. This is
the combinatorial step used at each point of a legal interleaving. -/
theorem legal_heads (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {A B : Finset V} (dis : Disjoint A B)
    (ca : Coreless G A) (cb : Coreless G B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) :
    (Coreless G (A.erase u) ∧ Coreless G (insert u B)) ∨
    (Coreless G (insert v A) ∧ Coreless G (B.erase v)) ∨
    (Coreless G (insert v (A.erase u)) ∧
      Coreless G (insert u (B.erase v)) ∧ G.Adj u v) := by
  by_cases aub : Coreless G (insert u B)
  · exact Or.inl ⟨coreless_mono G ca (erase_subset _ _),aub⟩
  by_cases bva : Coreless G (insert v A)
  · exact Or.inr (Or.inl ⟨bva,coreless_mono G cb (erase_subset _ _)⟩)
  obtain ⟨U,hU,cU⟩ := core_witness G bva
  obtain ⟨W,hW,cW⟩ := core_witness G aub
  have neq : u ≠ v := by
    intro f
    exact disjoint_left.mp dis hu (f.symm ▸ hv)
  have edge := (enlarged_cores G reg exc dis hU hW cU cW).2.2.2.2
  refine Or.inr (Or.inr ⟨?_,?_,edge⟩)
  · intro T hT cT
    have sub : T ⊆ insert v A := hT.trans (insert_subset_insert _ (erase_subset _ _))
    have inside := (enlarged_cores G reg exc dis sub hW cT cW).1
    rcases mem_insert.mp (hT inside) with same | rem
    · exact neq same
    · exact notMem_erase _ _ rem
  · intro T hT cT
    have sub : T ⊆ insert u B := hT.trans (insert_subset_insert _ (erase_subset _ _))
    have inside := (enlarged_cores G reg exc dis hU sub cU cT).2.2.2.1
    rcases mem_insert.mp (hT inside) with same | rem
    · exact neq same.symm
    · exact notMem_erase _ _ rem

def width (A : Finset V) : ℕ := arcs G A Aᶜ

theorem width_compl (A : Finset V) : width G Aᶜ = width G A := by
  unfold width
  rw [compl_compl,arcs_comm]

theorem erase_width (reg : G.IsRegularOfDegree 7)
    (A : Finset V) {x : V} (hx : x ∈ A) :
    width G (A.erase x)+7 = width G A+2*into G x A := by
  unfold width
  have before := split_arcs G A A reg
  have after := split_arcs G (A.erase x) (A.erase x) reg
  have rem := erase_arcs G A hx
  have size := card_erase_of_mem hx
  have positive : 0 < A.card := card_pos.mpr ⟨x,hx⟩
  omega

def MinimumLegal (A : Finset V) : Prop :=
  Coreless G A ∧ Coreless G Aᶜ ∧
    ∀ T, Coreless G T → Coreless G Tᶜ → width G A ≤ width G T

theorem minimum_compl {A : Finset V} (minA : MinimumLegal G A) :
    MinimumLegal G Aᶜ := by
  refine ⟨minA.2.1, by simpa using minA.1, ?_⟩
  intro T hT hC
  rw [width_compl]
  exact minA.2.2 T hT hC

theorem maximum_coreless (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (best : ∀ T, width G T ≤ width G A) :
    Coreless G A := by
  intro U sub cU
  obtain ⟨x,hx⟩ := cU.1
  have high := (cU.2 x hx).trans (into_mono G x sub)
  have inc := erase_width G reg A (sub hx)
  have dec := best (A.erase x)
  omega

theorem minimum_exists (reg : G.IsRegularOfDegree 7) :
    ∃ A : Finset V, MinimumLegal G A := by
  classical
  obtain ⟨B,_,best⟩ := (univ : Finset (Finset V)).exists_max_image
    (width G) ⟨∅,mem_univ _⟩
  have l : Coreless G B := maximum_coreless G reg (fun T => best T (mem_univ _))
  have r : Coreless G Bᶜ := by
    apply maximum_coreless G reg
    intro T
    rw [width_compl]
    exact best T (mem_univ _)
  let choices := (univ : Finset (Finset V)).filter
    (fun A => Coreless G A ∧ Coreless G Aᶜ)
  have first : B ∈ choices := mem_filter.mpr ⟨mem_univ _,l,r⟩
  obtain ⟨A,hA,small⟩ := choices.exists_min_image (width G) ⟨B,first⟩
  exact ⟨A,(mem_filter.mp hA).2.1,(mem_filter.mp hA).2.2,
    fun T hT hC => small T (mem_filter.mpr ⟨mem_univ _,hT,hC⟩)⟩

theorem legal_nonempty [Nonempty V] (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (minA : MinimumLegal G A) :
    A.Nonempty := by
  by_contra fail
  have empty := not_nonempty_iff_eq_empty.mp fail
  subst A
  have forbidden := minA.2.1
  rw [compl_empty] at forbidden
  apply forbidden univ Subset.rfl
  refine ⟨univ_nonempty,?_⟩
  intro x hx
  rw [into_eq]
  simp [SimpleGraph.card_neighborFinset_eq_degree,reg x]

theorem defect_exists [Nonempty V] (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (minA : MinimumLegal G A) :
    ∃ x ∈ A, into G x A ≤ 3 := by
  by_contra! high
  apply minA.1 A Subset.rfl
  exact ⟨legal_nonempty G reg minA, fun x hx => high x hx⟩

theorem blocked (reg : G.IsRegularOfDegree 7)
    {A : Finset V} (minA : MinimumLegal G A)
    {x : V} (hx : x ∈ A) (low : into G x A ≤ 3) :
    ¬ Coreless G (insert x Aᶜ) := by
  intro supposed
  have fresh : (A.erase x)ᶜ = insert x Aᶜ := by
    ext v
    simp
  have comparison := minA.2.2 (A.erase x)
    (coreless_mono G minA.1 (erase_subset _ _)) (by rw [fresh]; exact supposed)
  have moved := erase_width G reg A hx
  omega

theorem opposite_defects (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ A, Friendly G A)
    {A : Finset V} (minA : MinimumLegal G A)
    {u v : V} (hu : u ∈ A) (hv : v ∈ Aᶜ)
    (du : into G u A ≤ 3) (dv : into G v Aᶜ ≤ 3) :
    G.Adj u v ∧ into G u A = 3 ∧ into G v Aᶜ = 3 := by
  have left := blocked G reg (minimum_compl G minA) hv dv
  rw [compl_compl] at left
  obtain ⟨U,hU,cU⟩ := core_witness G left
  obtain ⟨W,hW,cW⟩ := core_witness G (blocked G reg minA hu du)
  have dis : Disjoint A Aᶜ := disjoint_left.mpr (fun _ ha hc => mem_compl.mp hc ha)
  obtain ⟨uin,_,_,vin,edge⟩ := enlarged_cores G reg exc dis hU hW cU cW
  have upperU := (cU.2 u uin).trans (into_mono G u hU)
  have upperV := (cW.2 v vin).trans (into_mono G v hW)
  rw [into_insert G _ _ _ (mem_compl.mp hv), if_pos edge] at upperU
  rw [into_insert G _ _ _ (fun hc => mem_compl.mp hc hu), if_pos edge.symm] at upperV
  exact ⟨edge, by omega, by omega⟩

theorem own_minimum [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ A, Friendly G A) {A : Finset V} (minA : MinimumLegal G A)
    (u : V) (hu : u ∈ A) : 3 ≤ into G u A := by
  obtain ⟨v,hv,dv⟩ := defect_exists G reg (minimum_compl G minA)
  by_cases du : into G u A ≤ 3
  · exact (opposite_defects G reg exc minA hu hv du dv).2.1.ge
  · omega

theorem at_most_four_defects [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ A, Friendly G A) {A : Finset V} (minA : MinimumLegal G A) :
    (A.filter (fun u => into G u A ≤ 3)).card ≤ 4 := by
  obtain ⟨v,hv,dv⟩ := defect_exists G reg (minimum_compl G minA)
  have minV := own_minimum G reg exc (minimum_compl G minA) v hv
  have seven := degree_split G reg v A
  have sub : A.filter (fun u => into G u A ≤ 3) ⊆ A.filter (G.Adj v) := by
    intro u h
    obtain ⟨hu,du⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hu,(opposite_defects G reg exc minA hu hv du dv).1.symm⟩
  exact (card_le_card sub).trans (show into G v A ≤ 4 by omega)

omit [Fintype V] in
theorem coreless_bound {A : Finset V} (ca : Coreless G A)
    (large : 3 ≤ A.card) : arcs G A A + 12 ≤ 6*A.card := by
  apply degenerate_bound G A large
  intro U sub neU
  by_contra! high
  exact ca U sub ⟨neU,fun x hx => high x hx⟩

theorem shore_size [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ A, Friendly G A) {A : Finset V} (minA : MinimumLegal G A) :
    Fintype.card V+12 ≤ 5*A.card := by
  obtain ⟨v,hv,dv⟩ := defect_exists G reg (minimum_compl G minA)
  have minV := own_minimum G reg exc (minimum_compl G minA) v hv
  have less := into_lt G Aᶜ hv
  have large : 3 ≤ Aᶜ.card := by omega
  have sparse := coreless_bound G minA.2.1 large
  have dense : 3*A.card ≤ arcs G A A := by
    calc
      _ = ∑ _v ∈ A, (3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (own_minimum G reg exc minA)
  have left := split_arcs G A A reg
  have right := split_arcs G Aᶜ A reg
  rw [arcs_comm G Aᶜ A] at right
  have size := card_compl A
  omega

/-- A signed isolated cost for moving I off its original shore A. -/
def isolatedCost (A I : Finset V) : ℤ :=
  2*(arcs G I A:ℤ)-7*(I.card:ℤ)-(arcs G I I:ℤ)

omit [Fintype V] in
theorem left_union_arcs (B P Q : Finset V) (disjoint : Disjoint P Q) :
    arcs G (P ∪ Q) B = arcs G P B + arcs G Q B := sum_union disjoint

/-- Exact change in width for moving the two specified sets at once. -/
theorem joint_width (reg : G.IsRegularOfDegree 7)
    (A I J : Finset V) (hi : I ⊆ A) (hj : J ⊆ Aᶜ) :
    (width G ((A \ I) ∪ J):ℤ)-(width G A:ℤ) =
      isolatedCost G A I + isolatedCost G Aᶜ J + 2*(arcs G I J:ℤ) := by
  let P := A \ I
  have dis : Disjoint P I := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have ds : Disjoint P J := by
    apply disjoint_left.mpr
    intro v hv hJ
    exact mem_compl.mp (hj hJ) (mem_sdiff.mp hv).1
  have parts : P ∪ I = A := by
    ext v
    constructor
    · intro h
      rcases mem_union.mp h with hp | i
      · exact (mem_sdiff.mp hp).1
      · exact hi i
    · intro h
      by_cases i : v ∈ I
      · exact mem_union.mpr (Or.inr i)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨h,i⟩))
  have size := card_union_of_disjoint dis
  have size' := card_union_of_disjoint ds
  have left := union_arcs G P I dis
  have right := union_arcs G P J ds
  have incoming := left_union_arcs G I P I dis
  have outgoing := left_union_arcs G J P I dis
  rw [parts] at size left incoming outgoing
  rw [arcs_comm G A I] at incoming
  rw [arcs_comm G A J] at outgoing
  have split := split_arcs G J A reg
  have before := split_arcs G A A reg
  have after := split_arcs G (P ∪ J) (P ∪ J) reg
  change (width G (P ∪ J):ℤ)-(width G A:ℤ) = _
  unfold width isolatedCost
  omega

/-- Any two moved prefixes that reach a legal state satisfy the
contact lower bound. The peeling data enter as the two exact changes. -/
theorem legal_contacts_graph (reg : G.IsRegularOfDegree 7)
    (A I J : Finset V) (hi : I ⊆ A) (hj : J ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (after : Coreless G ((A \ I) ∪ J))
    (opposite : Coreless G ((A \ I) ∪ J)ᶜ)
    (di dj : ℤ)
    (peelI : isolatedCost G A I = -(I.card:ℤ)-2*di)
    (peelJ : isolatedCost G Aᶜ J = -(J.card:ℤ)-2*dj) :
    (I.card:ℤ)+J.card+2*di+2*dj ≤ 2*(arcs G I J:ℤ) := by
  have legal := minA.2.2 _ after opposite
  have delta := joint_width G reg A I J hi hj
  omega

/-- Weight of a prefix calculated from its original own degrees. -/
def degreeWeight (A P : Finset V) : ℤ :=
  (arcs G P A:ℤ)-4*(P.card:ℤ)

/-- Thus for disjoint prefixes in a legal state, their own-degree
weights alone suffice once the indicated density threshold has been
reached. Peeling is used only through two nonnegative deficiencies,
which are expressed here as lower bounds on the prefix edge counts. -/
theorem friendly_from_legal_prefixes (reg : G.IsRegularOfDegree 7)
    (A P Q : Finset V) (hp : P ⊆ A) (hq : Q ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (after : Coreless G ((A \ P) ∪ Q))
    (opposite : Coreless G ((A \ P) ∪ Q)ᶜ)
    (large : 3 ≤ P.card+Q.card)
    (small : 4*(P.card+Q.card) < Fintype.card V+12)
    (weights : 3*((P.card:ℤ)+Q.card) <
      2*(degreeWeight G A P+degreeWeight G Aᶜ Q)+12)
    (peelP : 2*((P.card:ℤ)+degreeWeight G A P) ≤ (arcs G P P:ℤ))
    (peelQ : 2*((Q.card:ℤ)+degreeWeight G Aᶜ Q) ≤ (arcs G Q Q:ℤ)) :
    ∃ S : Finset V, Friendly G S := by
  have dis : Disjoint P Q :=
    disjoint_left.mpr (fun _ p q => mem_compl.mp (hq q) (hp p))
  have legal := minA.2.2 _ after opposite
  have delta := joint_width G reg A P Q hp hq
  apply friendly_from_prefixes G reg P Q dis large small
    (degreeWeight G A P) (degreeWeight G Aᶜ Q) 0 0 weights
  · simpa using peelP
  · simpa using peelQ
  · unfold isolatedCost at delta
    unfold degreeWeight at peelP peelQ
    omega
  · omega

end LegalCuts

end SevenPrefixProof

namespace SevenPrefixProof
open Finset

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A peeling step changes isolated cost by twice the current remaining
degree, minus seven. The looplessness of G lets us count before removal. -/
theorem peeling_step_cost {A S : Finset V} (hS : S ⊆ A)
    {v : V} (hv : v ∉ S) :
    isolatedCost G A (insert v S) =
      isolatedCost G A S + 2 * (into G v (A \ S) : ℤ) - 7 := by
  have split : into G v A = into G v (A \ S) + into G v S := by
    have hdis : Disjoint ((A \ S).filter (G.Adj v)) (S.filter (G.Adj v)) := by
      apply disjoint_left.mpr
      intro z hz hz'
      exact (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz').1
    unfold into
    rw [← card_union_of_disjoint hdis, ← filter_union, sdiff_union_of_subset hS]
  have outer : arcs G (insert v S) A = into G v A + arcs G S A :=
    sum_insert hv
  have inner := erase_arcs G (insert v S) (mem_insert_self v S)
  rw [erase_insert hv, into_insert G v v S hv] at inner
  simp only [SimpleGraph.irrefl, if_false, Nat.add_zero] at inner
  unfold isolatedCost
  rw [outer, inner, card_insert_of_notMem hv]
  omega

/-- Every coreless finite shore has a complete peeling order. The cost
bound holds at every prefix, even the empty one. -/
theorem peeling_prefixes_strong (A : Finset V) (ca : Coreless G A) :
    ∃ P : ℕ → Finset V, P 0 = ∅ ∧
      (∀ i : ℕ, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v (A \ P i) ≤ 3) ∧
      ∀ i : ℕ, i ≤ A.card → P i ⊆ A ∧ (P i).card = i ∧
        isolatedCost G A (P i) ≤ -(i : ℤ) := by
  classical
  have advance (S : Finset V) :
      ∃ T : Finset V, S.card < A.card →
        ∃ v ∈ A, v ∉ S ∧ T = insert v S ∧ into G v (A \ S) ≤ 3 := by
    by_cases lt : S.card < A.card
    · have ne : (A \ S).Nonempty := by
        apply sdiff_nonempty.mpr
        exact fun sub => (Nat.not_le_of_lt lt) (card_le_card sub)
      have low : ∃ v ∈ A \ S, into G v (A \ S) ≤ 3 := by
        by_contra! high
        exact ca (A \ S) sdiff_subset ⟨ne, fun x hx => high x hx⟩
      obtain ⟨v, hv, hd⟩ := low
      exact ⟨insert v S, fun _ => ⟨v, (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2, rfl, hd⟩⟩
    · exact ⟨S, fun h => (lt h).elim⟩
  choose next hnext using advance
  let P : ℕ → Finset V := Nat.rec ∅ (fun _ S => next S)
  have step (i : ℕ) (lt : (P i).card < A.card) :
      ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i) ∧ into G v (A \ P i) ≤ 3 :=
    hnext (P i) lt
  have bounds (i : ℕ) (small : i ≤ A.card) :
      P i ⊆ A ∧ (P i).card = i ∧ isolatedCost G A (P i) ≤ -(i : ℤ) := by
    induction i with
    | zero =>
      change (∅ : Finset V) ⊆ A ∧ (∅ : Finset V).card = 0 ∧
        isolatedCost G A ∅ ≤ -((0 : ℕ) : ℤ)
      simp [isolatedCost, arcs]
    | succ i ih =>
      obtain ⟨sub, size, cost⟩ := ih (by omega)
      obtain ⟨v, hv, fresh, eq, low⟩ := step i (by omega)
      rw [eq, card_insert_of_notMem fresh, peeling_step_cost G sub fresh]
      exact ⟨insert_subset hv sub, by omega, by omega⟩
  refine ⟨P, rfl, ?_, bounds⟩
  intro i lt
  have eq := (bounds i lt.le).2.1
  exact step i (by omega)

theorem peeling_prefixes (A : Finset V) (ca : Coreless G A) :
    ∃ P : ℕ → Finset V, P 0 = ∅ ∧
      (∀ i : ℕ, i < A.card → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i)) ∧
      ∀ i : ℕ, i ≤ A.card → isolatedCost G A (P i) ≤ -(i : ℤ) := by
  obtain ⟨P, start, step, bounds⟩ := peeling_prefixes_strong G A ca
  refine ⟨P, start, ?_, fun i hi => (bounds i hi).2.2⟩
  intro i hi
  obtain ⟨v, hv, fresh, eq, _⟩ := step i hi
  exact ⟨v, hv, fresh, eq⟩

section Defects
variable [Fintype V] [Nonempty V]

/-- There are at most four original defects. Each costs at most one
unit of weight on any subset of the shore. -/
theorem uniform_weight_floor (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) {A P : Finset V}
    (minA : MinimumLegal G A) (hp : P ⊆ A) :
    -4 ≤ degreeWeight G A P := by
  have bad : (P.filter (fun v => into G v A ≤ 3)).card ≤ 4 := by
    apply le_trans _ (at_most_four_defects G reg exc minA)
    exact card_le_card (filter_subset_filter _ hp)
  have total : 4 * P.card ≤ arcs G P A + (P.filter (fun v => into G v A ≤ 3)).card := by
    calc
      _ = ∑ _v ∈ P, (4 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ P, (into G v A + if into G v A ≤ 3 then 1 else 0) := by
        apply sum_le_sum
        intro v hv
        have := own_minimum G reg exc minA v (hp hv)
        split <;> omega
      _ = _ := by simp [arcs, sum_add_distrib]
  unfold degreeWeight
  omega

/-- A subset of one shore can send at most three edges per vertex,
plus four in total, to any subset of the opposite shore. -/
theorem cross_cap (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) {A P Q : Finset V}
    (minA : MinimumLegal G A) (hp : P ⊆ A) (hq : Q ⊆ Aᶜ) :
    arcs G P Q ≤ 3 * P.card + 4 := by
  have floor := uniform_weight_floor G reg exc minA hp
  have split := split_arcs G P A reg
  have subset : arcs G P Q ≤ arcs G P Aᶜ :=
    sum_le_sum (fun v _ => into_mono G v hq)
  unfold degreeWeight at floor
  omega

end Defects

section Deficiency

/-- Signed deficiency. On a peeling prefix this is the sum of 3 minus
remaining degree at removal. It is defined also on arbitrary sets,
where this value can be negative. -/
def prefixDeficit (A P : Finset V) : ℤ :=
  (arcs G P P : ℤ) / 2 - (P.card : ℤ) - degreeWeight G A P

omit [DecidableEq V] in
theorem twice_internal_half (S : Finset V) :
    2 * ((arcs G S S : ℤ) / 2) = (arcs G S S : ℤ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨v, hv⟩ := h
      have even := ih (S.erase v) (erase_ssubset hv)
      rw [erase_arcs G S hv]
      omega
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [arcs]

omit [DecidableEq V] in
theorem prefix_arcs_exact (A P : Finset V) :
    (arcs G P P : ℤ) =
      2 * ((P.card : ℤ) + degreeWeight G A P + prefixDeficit G A P) := by
  have even := twice_internal_half G P
  unfold prefixDeficit
  omega

omit [DecidableEq V] in
theorem prefix_cost_exact (A P : Finset V) :
    isolatedCost G A P = -(P.card : ℤ) - 2 * prefixDeficit G A P := by
  have eq := prefix_arcs_exact G A P
  unfold isolatedCost
  unfold degreeWeight at eq
  omega

omit [DecidableEq V] in
theorem prefix_deficit_nonneg {A P : Finset V}
    (peel : isolatedCost G A P ≤ -(P.card : ℤ)) :
    0 ≤ prefixDeficit G A P := by
  have eq := prefix_cost_exact G A P
  omega

theorem prefix_deficit_step {A P : Finset V} (hp : P ⊆ A)
    {v : V} (fresh : v ∉ P) :
    prefixDeficit G A (insert v P) =
      prefixDeficit G A P + 3 - (into G v (A \ P) : ℤ) := by
  have before := prefix_cost_exact G A P
  have after := prefix_cost_exact G A (insert v P)
  rw [card_insert_of_notMem fresh, peeling_step_cost G hp fresh] at after
  omega

/-- A partial interval after P cannot receive more arcs from P than the
whole remaining suffix. -/
theorem prefix_boundary_graph {A P Y : Finset V} (hp : P ⊆ A)
    (hy : Y ⊆ A \ P) :
    (arcs G P Y : ℤ) ≤ 2 * (P.card : ℤ) - degreeWeight G A P -
      2 * prefixDeficit G A P := by
  have bound : arcs G P Y ≤ arcs G P (A \ P) :=
    sum_le_sum (fun v _ => into_mono G v hy)
  have dis : Disjoint (A \ P) P := by
    exact disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have split := left_union_arcs G P (A \ P) P dis
  rw [sdiff_union_of_subset hp, arcs_comm G A P, arcs_comm G (A \ P) P] at split
  have internal := prefix_arcs_exact G A P
  unfold degreeWeight at internal ⊢
  omega

theorem prefix_degree_graph {A P : Finset V} (hp : P ⊆ A) :
    2 * prefixDeficit G A P + degreeWeight G A P ≤ 2 * (P.card : ℤ) := by
  have bound := prefix_boundary_graph G hp (Subset.rfl : A \ P ⊆ A \ P)
  omega

/-- Exact charge and edge excess of a shifted interval. Here T is a
larger prefix, P a smaller prefix, and Q is the opposite moved set. -/
theorem interval_identities_graph (A : Finset V)
    {P T : Finset V} (hp : P ⊆ T) (Q : Finset V) :
    let Y := T \ P
    isolatedCost G A Y + 2 * (arcs G Y Q : ℤ) =
      -(T.card : ℤ) + (P.card : ℤ) - 2 * prefixDeficit G A T +
        2 * prefixDeficit G A P + 2 * (arcs G P Y : ℤ) + 2 * (arcs G Y Q : ℤ) ∧
    (arcs G Y Y : ℤ) / 2 - (Y.card : ℤ) =
      degreeWeight G A T + prefixDeficit G A T - degreeWeight G A P -
        prefixDeficit G A P - (arcs G P Y : ℤ) := by
  dsimp only
  have dis : Disjoint (T \ P) P := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have split := union_arcs G (T \ P) P dis
  have outward := left_union_arcs G A (T \ P) P dis
  have card := card_union_of_disjoint dis
  rw [sdiff_union_of_subset hp, arcs_comm G (T \ P) P] at split
  rw [sdiff_union_of_subset hp] at outward card
  have left := prefix_arcs_exact G A P
  have right := prefix_arcs_exact G A T
  have even := twice_internal_half G (T \ P)
  unfold degreeWeight at left right ⊢
  unfold isolatedCost
  constructor <;> omega

variable [Fintype V]

theorem weight_cross_bound (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hq : Q ⊆ Aᶜ) :
    (arcs G P Q : ℤ) ≤ 3 * (P.card : ℤ) - degreeWeight G A P := by
  have subset : arcs G P Q ≤ arcs G P Aᶜ :=
    sum_le_sum (fun v _ => into_mono G v hq)
  have split := split_arcs G P A reg
  unfold degreeWeight
  omega

/-- Contacts into the shifted interval must fit in the crossing budget
left after accounting for the prefix P. -/
theorem interval_cross_graph (reg : G.IsRegularOfDegree 7)
    {A P T : Finset V} (hp : P ⊆ T) (ht : T ⊆ A) (Q : Finset V) :
    (arcs G (T \ P) Q : ℤ) + (arcs G P Q : ℤ) ≤
      3 * (Q.card : ℤ) - degreeWeight G Aᶜ Q := by
  have dis : Disjoint (T \ P) P := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
  have split := left_union_arcs G Q (T \ P) P dis
  rw [sdiff_union_of_subset hp, arcs_comm G T Q] at split
  have bound := weight_cross_bound G reg (P := Q) (A := Aᶜ)
    (show T ⊆ Aᶜᶜ by simpa using ht)
  omega

end Deficiency

end SevenPrefixProof

/-!
# Interleaving ordered legal moves in a degree-seven exception

The two input orders are independent. Neither is required to be a peeling
order. A step advances one list or exchanges both heads simultaneously.
-/

namespace SevenPrefixProof

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A list represented by its prefix sets, specified only through length a. -/
def PrefixChain (A : Finset V) (P : ℕ → Finset V) (a : ℕ) : Prop :=
  P 0 = ∅ ∧ ∀ i, i < a → ∃ u ∈ A, u ∉ P i ∧ P (i+1) = insert u (P i)

section Chains
omit [Fintype V]
variable {A : Finset V} {P : ℕ → Finset V} {a : ℕ}

theorem PrefixChain.subset (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    P i ⊆ A := by
  induction i with
  | zero => rw [hp.1]; exact empty_subset _
  | succ i ih =>
    obtain ⟨v, hv, _, he⟩ := hp.2 i hi
    rw [he]
    exact insert_subset hv (ih (by omega))

theorem PrefixChain.card (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    (P i).card = i := by
  induction i with
  | zero => rw [hp.1]; exact card_empty
  | succ i ih =>
    obtain ⟨v, _, hv, he⟩ := hp.2 i hi
    rw [he, card_insert_of_notMem hv, ih (by omega)]

theorem PrefixChain.mono (hp : PrefixChain A P a) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ a) :
    P i ⊆ P j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Subset.rfl
  | succ j ih =>
    by_cases h : i = j+1
    · subst i; exact Subset.rfl
    obtain ⟨v, _, _, he⟩ := hp.2 j hj
    rw [he]
    exact (ih (by omega) (by omega)).trans (subset_insert _ _)

theorem PrefixChain.truncate (hp : PrefixChain A P a) {i : ℕ} (hi : i ≤ a) :
    PrefixChain A P i :=
  ⟨hp.1, fun j hj => hp.2 j (lt_of_lt_of_le hj hi)⟩

end Chains

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- While both lists have a next head, a legal state can always advance by
one entry on one or both sides. -/
theorem interleave_step (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    {i j : ℕ} (hi : i < a) (hj : j < b)
    (cl : Coreless G ((A \ P i) ∪ Q j)) (cr : Coreless G ((A \ P i) ∪ Q j)ᶜ) :
    ∃ x y, i ≤ x ∧ x ≤ i+1 ∧ j ≤ y ∧ y ≤ j+1 ∧ i+j < x+y ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ := by
  obtain ⟨u, ua, un, pu⟩ := hp.2 i hi
  obtain ⟨v, vb, vn, qv⟩ := hq.2 j hj
  let L := (A \ P i) ∪ Q j
  have hv : v ∈ Lᶜ := by
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with h | h
    · exact mem_compl.mp vb (mem_sdiff.mp h).1
    · exact vn h
  have hu : u ∈ L := mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ua, un⟩))
  have du : u ∉ Q j := fun h => mem_compl.mp (hq.subset hj.le h) ua
  have up : (A \ P (i+1)) ∪ Q j = L.erase u := by
    rw [pu]
    ext z
    by_cases he : z = u
    · subst z; simp [du]
    · simp [L, he]
  have add (x : ℕ) : (A \ P x) ∪ Q (j+1) = insert v ((A \ P x) ∪ Q j) := by
    rw [qv]
    ext z
    by_cases he : z = v
    · subst z; simp
    · simp [he]
  have revU : (L.erase u)ᶜ = insert u Lᶜ := by
    ext z
    by_cases he : z = u
    · subst z; simp
    · simp [he]
  have revV : (insert v L)ᶜ = Lᶜ.erase v := by
    ext z
    by_cases he : z = v
    · subst z; simp
    · simp [he]
  have ne : u ≠ v := fun h => mem_compl.mp vb (h ▸ ua)
  have revUV : (insert v (L.erase u))ᶜ = insert u (Lᶜ.erase v) := by
    ext z
    by_cases he : z = u
    · subst z; simp [ne]
    · by_cases he' : z = v
      · subst z; simp [Ne.symm ne]
      · simp [he, he']
  have dis : Disjoint L Lᶜ := disjoint_left.mpr (fun _ h hc => mem_compl.mp hc h)
  rcases legal_heads G reg exc dis cl cr hu hv with r | r | r
  · refine ⟨i+1, j, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [up, revU]
    exact r
  · refine ⟨i, j+1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [add]
    change Coreless G (insert v L) ∧ Coreless G (insert v L)ᶜ
    rw [revV]
    exact r
  · refine ⟨i+1, j+1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [add, up, revUV]
    exact ⟨r.1, r.2.1⟩

/-- Given a stopping predicate true on both terminal edges, find two consecutive
legal states straddling it. Monotonicity of the predicate is not required. -/
theorem interleave_until (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (stop : ℕ → ℕ → Prop) (start : ¬ stop 0 0)
    (doneA : ∀ j, j ≤ b → stop a j) (doneB : ∀ i, i ≤ a → stop i b) :
    ∃ i j x y, x ≤ a ∧ y ≤ b ∧ i ≤ x ∧ x ≤ i+1 ∧ j ≤ y ∧ y ≤ j+1 ∧
       i+j < x+y ∧ ¬ stop i j ∧ stop x y ∧
       Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ ∧
       Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ := by
  by_contra bad
  have reach (k : ℕ) : ∃ i j, i ≤ a ∧ j ≤ b ∧ k ≤ i+j ∧ ¬ stop i j ∧
      Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ := by
    induction k with
    | zero =>
      refine ⟨0, 0, by omega, by omega, by omega, start, ?_⟩
      simpa [hp.1, hq.1] using And.intro ca cb
    | succ k ih =>
      obtain ⟨i,j,hi,hj,hk,hstop,cl,cr⟩ := ih
      have hia : i < a := lt_of_le_of_ne hi (by
        intro e
        subst i
        exact hstop (doneA j hj))
      have hjb : j < b := lt_of_le_of_ne hj (by
        intro e
        subst j
        exact hstop (doneB i hi))
      obtain ⟨x,y,hix,hxi,hjy,hyj,hs,cl',cr'⟩ :=
        interleave_step G reg exc hp hq hia hjb cl cr
      refine ⟨x,y,by omega,by omega,by omega,?_,cl',cr'⟩
      intro halt
      exact bad ⟨i,j,x,y,by omega,by omega,hix,hxi,hjy,hyj,hs,hstop,halt,cl,cr,cl',cr'⟩
  obtain ⟨i,j,hi,hj,hk,_⟩ := reach (a+b+1)
  omega

/-- Interleave two arbitrary lists through the end of either list. -/
theorem interleave_end (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ (i=a ∨ j=b) ∧
      Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ := by
  by_cases hz : 0 = a ∨ 0 = b
  · refine ⟨0, 0, by omega, by omega, hz, ?_⟩
    simpa [hp.1, hq.1] using And.intro ca cb
  obtain ⟨_,_,i,j,hi,hj,_,_,_,_,_,_,stop,_,_,cl,cr⟩ :=
    interleave_until G reg exc ca cb hp hq (fun x y => x=a ∨ y=b) hz
      (fun _ _ => Or.inl rfl) (fun _ _ => Or.inr rfl)
  exact ⟨i,j,hi,hj,stop,cl,cr⟩

/-- A total of u moved vertices can be reached with at most one extra vertex
because only a simultaneous exchange can skip a size. -/
theorem interleave_size (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (u : ℕ) (ha : u ≤ a) (hb : u ≤ b) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ u ≤ i+j ∧ i+j ≤ u+1 ∧
      Coreless G ((A \ P i) ∪ Q j) ∧ Coreless G ((A \ P i) ∪ Q j)ᶜ := by
  by_cases hz : u = 0
  · refine ⟨0, 0, by omega, by omega, by omega, by omega, ?_⟩
    simpa [hp.1, hq.1] using And.intro ca cb
  obtain ⟨x,y,i,j,hi,hj,hxi,hix,hyj,hjy,_,first,stop,_,_,cl,cr⟩ :=
    interleave_until G reg exc ca cb hp hq (fun x y => u ≤ x+y) (by omega)
      (fun _ _ => by omega) (fun _ _ => by omega)
  exact ⟨i,j,hi,hj,stop,by omega,cl,cr⟩

/-- Restarting from a minimum legal cut, an order with negative final cost
after reserving all opposite contacts must rise to the full opposite length
somewhere along the way. The P list need not itself be a peeling order. -/
theorem required_peak (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (peel : ∀ j, j ≤ b → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (negative : isolatedCost G A (P a) + 2*(arcs G (P a) (Q b):ℤ) < 0) :
    ∃ i ≤ a, (b:ℤ) ≤ isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) := by
  obtain ⟨i,j,hi,hj,hend,cl,cr⟩ :=
    interleave_end G reg exc minA.1 minA.2.1 hp hq
  have legal := minA.2.2 _ cl cr
  have eq := joint_width G reg A (P i) (Q j) (hp.subset hi) (hq.subset hj)
  have dec := peel j hj
  have mono : arcs G (P i) (Q j) ≤ arcs G (P i) (Q b) := by
    unfold arcs
    exact sum_le_sum (fun x _ => into_mono G x (hq.mono hj le_rfl))
  have temp : (j:ℤ) ≤ isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) := by omega
  rcases hend with h | h
  · subst i
    omega
  · subst j
    exact ⟨i,hi,temp⟩

/-- All contacts with a subset of the opposite shore must fit into the
crossing degree left over from the original own degrees. -/
theorem contact_capacity (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hp : P ⊆ A) :
    (arcs G P Q:ℤ) ≤ 3*(Q.card:ℤ) - degreeWeight G Aᶜ Q := by
  have mono : arcs G Q P ≤ arcs G Q A := by
    unfold arcs
    exact sum_le_sum (fun x _ => into_mono G x hp)
  have sum := split_arcs G Q A reg
  rw [arcs_comm G P Q]
  unfold degreeWeight
  omega

/-- A detour of cost strictly below the other prefix length at every
step must have nonnegative final cost, even if it does not peel. -/
theorem low_peak_obstruction (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (peel : ∀ j, j ≤ b → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (low : ∀ i, i ≤ a → isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) < (b:ℤ)) :
    0 ≤ isolatedCost G A (P a) + 2*(arcs G (P a) (Q b):ℤ) := by
  by_contra! hneg
  obtain ⟨i,hi,cost⟩ := required_peak G reg exc minA hp hq peel hneg
  exact (low i hi).not_ge cost

/-- The original cost deficit of a low-peak subset is bounded by twice the
residual contact budget on the opposite prefix. -/
theorem low_peak_capacity (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (peel : ∀ j, j ≤ b → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (low : ∀ i, i ≤ a → isolatedCost G A (P i) + 2*(arcs G (P i) (Q b):ℤ) < (b:ℤ)) :
    -(isolatedCost G A (P a)) ≤ 2*(3*(b:ℤ)-degreeWeight G Aᶜ (Q b)) := by
  have ob := low_peak_obstruction G reg exc minA hp hq peel low
  have cap := contact_capacity G reg (Q := Q b) (hp.subset (le_refl a))
  rw [hq.card (le_refl b)] at cap
  omega

/-- Both prefix-length ratios, with their actual degree weights. -/
theorem legal_prefix_balance (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hp : P ⊆ A) (hq : Q ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (cl : Coreless G ((A \ P) ∪ Q)) (cr : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card:ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card:ℤ)) :
    (P.card:ℤ) + Q.card ≤ 2*(arcs G P Q:ℤ) ∧
    (P.card:ℤ) ≤ 5*(Q.card:ℤ) - 2*degreeWeight G Aᶜ Q ∧
    (Q.card:ℤ) ≤ 5*(P.card:ℤ) - 2*degreeWeight G A P := by
  have left := contact_capacity G reg (Q := Q) hp
  have right := contact_capacity G reg (Q := P) hq
  rw [compl_compl, arcs_comm G Q P] at right
  have legal := minA.2.2 _ cl cr
  have eq := joint_width G reg A P Q hp hq
  omega

/-- Every legal peeling state with total size u has at least u/14 vertices
on either side, so both lists grow whenever their combined length grows. -/
theorem legal_prefix_lengths (reg : G.IsRegularOfDegree 7)
    {A P Q : Finset V} (hp : P ⊆ A) (hq : Q ⊆ Aᶜ)
    (minA : MinimumLegal G A)
    (cl : Coreless G ((A \ P) ∪ Q)) (cr : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card:ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card:ℤ)) :
    P.card + Q.card ≤ 14*P.card ∧ P.card + Q.card ≤ 14*Q.card := by
  have both := (legal_prefix_balance G reg hp hq minA cl cr peelP peelQ).1
  have left := split_arcs G P Q reg
  have right := split_arcs G Q P reg
  rw [arcs_comm G Q P] at right
  omega

end SevenPrefixProof

namespace SevenPrefixProof
open Finset OMA.S_opg_friendly_partitions

section Graph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem official_iff (reg : G.IsRegularOfDegree 7) (A : Finset V) :
    IsFriendlyPartition G A ↔ Friendly G A := by
  have h (v : V) := degree_split G reg v A
  simp only [into_eq, mem_compl] at h
  constructor
  · rintro ⟨ha, hb, ok⟩
    refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
    · intro v hv
      have p := ok v
      simp only [hv, iff_true] at p
      rw [into_eq]
      specialize h v
      omega
    · intro v hv
      have p := ok v
      simp only [mem_compl] at hv
      simp only [hv, iff_false, not_not] at p
      simp only [into_eq, mem_compl]
      specialize h v
      omega
  · rintro ⟨⟨ha, da⟩, ⟨hb, db⟩⟩
    refine ⟨ha, hb, ?_⟩
    intro v
    specialize h v
    by_cases hv : v ∈ A
    · specialize da v hv
      rw [into_eq] at da
      simp only [hv, iff_true]
      omega
    · specialize db v (mem_compl.mpr hv)
      simp only [into_eq, mem_compl] at db
      simp only [hv, iff_false, not_not]
      omega

/-- Low-cost moves for the full length of one shore. -/
def Peels (A : Finset V) (P : ℕ → Finset V) : Prop :=
  PrefixChain A P A.card ∧ ∀ i, i ≤ A.card → isolatedCost G A (P i) ≤ -(i:ℤ)

omit [Fintype V] in
theorem peels_exist {A : Finset V} (ca : Coreless G A) :
    ∃ P, Peels G A P := by
  obtain ⟨P, hi, hs, hc⟩ := peeling_prefixes G A ca
  exact ⟨P, ⟨hi, hs⟩, hc⟩

/-- A failure forces a light prefix in a controlled window on at least one side.
All constants are finite. The quantifiers range over arbitrary choices of BOTH
orders. This conclusion is available without the probabilistic lemma. -/
theorem light_prefix [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) {A : Finset V} (mn : MinimumLegal G A)
    {P Q : ℕ → Finset V} (p : Peels G A P) (q : Peels G Aᶜ Q)
    (u : ℕ) (lo : 3 ≤ u) (hi : 5*u ≤ Fintype.card V) :
    (∃ i, i ≤ A.card ∧ u ≤ 6*i+8 ∧ i ≤ u+1 ∧
      2*degreeWeight G A (P i)+6 ≤ 3*(i:ℤ)) ∨
    (∃ j, j ≤ Aᶜ.card ∧ u ≤ 6*j+8 ∧ j ≤ u+1 ∧
      2*degreeWeight G Aᶜ (Q j)+6 ≤ 3*(j:ℤ)) := by
  have cm := minimum_compl G mn
  have na := shore_size G reg exc mn
  have nb := shore_size G reg exc cm
  obtain ⟨i,j,hi',hj,bot,top,ca,cb⟩ := interleave_size G reg exc mn.1 mn.2.1
    p.1 q.1 u (by omega) (by omega)
  have si := p.1.subset hi'
  have sj := q.1.subset hj
  have ci := p.1.card hi'
  have cj := q.1.card hj
  have pi := p.2 i hi'
  have pj := q.2 j hj
  have delta := joint_width G reg A (P i) (Q j) si sj
  have wd := mn.2.2 _ ca cb
  have cap := cross_cap G reg exc mn si sj
  have cap' := cross_cap G reg exc cm sj (show P i ⊆ Aᶜᶜ by simpa using si)
  rw [arcs_comm G (Q j) (P i)] at cap'
  have l : u ≤ 6*i+8 := by omega
  have r : u ≤ 6*j+8 := by omega
  by_cases h : 2*degreeWeight G A (P i)+6 ≤ 3*(i:ℤ)
  · exact Or.inl ⟨i,hi',l,by omega,h⟩
  by_cases k : 2*degreeWeight G Aᶜ (Q j)+6 ≤ 3*(j:ℤ)
  · exact Or.inr ⟨j,hj,r,by omega,k⟩
  exfalso
  apply exc
  apply friendly_from_legal_prefixes G reg A (P i) (Q j) si sj mn ca cb
    (by omega) (by omega) (by omega)
  · unfold isolatedCost at pi
    unfold degreeWeight
    omega
  · unfold isolatedCost at pj
    unfold degreeWeight
    omega

/-- At each scale the obstruction can be placed on ONE shore before
the opponent chooses its order. -/
theorem obstructed_shore [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S)
    (u : ℕ) (lo : 3 ≤ u) (hi : 5*u ≤ Fintype.card V) :
    ∃ A, MinimumLegal G A ∧ (∃ P, Peels G A P) ∧
    ∀ P, Peels G A P → ∃ i, i ≤ A.card ∧ u ≤ 6*i+8 ∧ i ≤ u+1 ∧
      2*degreeWeight G A (P i)+6 ≤ 3*(i:ℤ) := by
  obtain ⟨A,mn⟩ := minimum_exists G reg
  by_cases h : ∀ P, Peels G A P → ∃ i, i ≤ A.card ∧ u ≤ 6*i+8 ∧ i ≤ u+1 ∧
      2*degreeWeight G A (P i)+6 ≤ 3*(i:ℤ)
  · exact ⟨A, mn, peels_exist G mn.1, h⟩
  push Not at h
  obtain ⟨P,hp,fail⟩ := h
  refine ⟨Aᶜ, minimum_compl G mn, peels_exist G mn.2.1, ?_⟩
  intro Q hq
  rcases light_prefix G reg exc mn hp hq u lo hi with a|a
  · obtain ⟨i,hi',bot,top,small⟩ := a
    exact (not_lt_of_ge small (fail i hi' bot top)).elim
  · exact a
end Graph
end SevenPrefixProof

open SevenPrefixProof

theorem PrefixEstimates.light : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ reg bad _ _ _ _ _ u lo hi
  have hn : 0 < Fintype.card V := by omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp hn
  have exc : ¬ ∃ S, Friendly G S := by
    rintro ⟨S, good⟩
    exact bad ⟨S, (official_iff G reg S).mpr good⟩
  obtain ⟨A, mn, _, obs⟩ := obstructed_shore G reg exc u lo hi
  exact ⟨A, mn, obs⟩

theorem PrefixEstimates.assembled : OMA.R_opg_friendly_partitions_R2_H2_R1.H1 :=
  OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1.main PrefixEstimates.light PrefixEstimates.high

#oma_guard proof PrefixEstimates.light OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1.H1
#oma_guard proof PrefixEstimates.assembled OMA.R_opg_friendly_partitions_R2_H2_R1.H1
#print axioms PrefixEstimates.light
#print axioms PrefixEstimates.assembled

#oma_guard proof PrefixEstimates.peak OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1.H3
#print axioms PrefixEstimates.peak

#oma_guard proof PrefixEstimates.negative OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1
#print axioms PrefixEstimates.negative

#oma_guard proof PrefixEstimates.scalar OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2
#print axioms PrefixEstimates.scalar

#oma_guard proof PrefixEstimates.support OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3
#print axioms PrefixEstimates.support
#oma_guard proof PrefixEstimates.envelope OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1
#print axioms PrefixEstimates.envelope

#oma_guard proof PrefixEstimates.region OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2
#print axioms PrefixEstimates.region
#oma_guard proof OMA.solution OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1
#print axioms OMA.solution
#oma_guard proof TransferProof.graphTransfer OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2
#print axioms TransferProof.graphTransfer

end
