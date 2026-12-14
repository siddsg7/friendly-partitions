import SevenRoot
namespace PrefixDensityGraph

section Prefix

/-- Count the edges directed from a prefix to its own unprocessed suffix.
Here e = size + W + D, where W is degree minus four and D is deficiency. -/
theorem prefix_boundary (x W D e b : ℚ)
    (inside : e = x + W + D) (degree : 2*e + b ≤ 4*x + W) :
    b ≤ 2*x - W - 2*D := by linarith

/-- A legal interleaving at a minimum legal cut forces a lower bound on
the number of contacts between the two moved prefixes. -/
theorem legal_contact (x y Dx Dy f width : ℚ)
    (minimum : 0 ≤ width)
    (change : width = -x - 2*Dx - y - 2*Dy + 2*f) :
    x + y + 2*Dx + 2*Dy ≤ 2*f := by linarith

theorem prefix_ratio (x y Dx Dy f W m ε : ℚ)
    (contact : x + y + 2*Dx + 2*Dy ≤ 2*f)
    (capacity : f ≤ 3*y - W) (old : m*y - ε ≤ W)
    (dx : 0 ≤ Dx) (dy : 0 ≤ Dy) :
    x ≤ (5-2*m)*y + 2*ε := by linarith

/-- Y is P_t minus P_x. The edge correction b is between P_x and Y.
The variable q counts edges between Y and the moved opposite prefix.
The tree count u converts total excess to positive component excess. -/
theorem interval_identities
    (t x Wt Wx Dt Dx et ex b q eY u N E : ℚ)
    (full : et = t + Wt + Dt)
    (part : ex = x + Wx + Dx)
    (split : et = ex + b + eY)
    (charge : N = (t-x) + 2*(Wt-Wx) - 2*eY + 2*q)
    (excess : E = eY - (t-x) + u) :
    N = -t+x-2*Dt+2*Dx+2*b+2*q ∧
    E = Wt+Dt-Wx-Dx-b+u := by constructor <;> linarith

/-- The N substitution uses both contact estimates on the opposite prefix.
No approximation is made in the definition of R. -/
theorem interval_charge
    (m t x y Dt Dx Dy b q f Wy N ε : ℚ)
    (charge : N = -t+x-2*Dt+2*Dx+2*b+2*q)
    (cross : q+f ≤ 3*y-Wy)
    (old : m*y-ε ≤ Wy)
    (legal : x+y+2*Dx+2*Dy ≤ 2*f)
    (dy : 0 ≤ Dy) :
    let d := 5-2*m
    let R := (2-m)*x-b+Dt
    N ≤ -t+(d-1)*x+d*y-2*R+2*ε := by
  dsimp
  linarith

/-- E is at most E₀+R plus one prefix error and the tree count. -/
theorem interval_excess
    (m M t x Wt Wx Dt Dx b u E ε : ℚ)
    (excess : E = Wt+Dt-Wx-Dx-b+u)
    (old : m*x-ε ≤ Wx)
    (test : Wt ≤ M*t)
    (dx : 0 ≤ Dx) :
    E ≤ M*t-2*x+((2-m)*x-b+Dt)+ε+u := by linarith

theorem interval_remainder
    (m t x Wt Wx Dt Dx b ε : ℚ)
    (old : m*x-ε ≤ Wx)
    (boundary : b ≤ 2*x-Wx-2*Dx)
    (nonneg : 0 ≤ b) (dx : 0 ≤ Dx) (dt : 0 ≤ Dt)
    (degree : 2*Dt+Wt ≤ 2*t)
    (weight : -ε ≤ Wt)
    (room : (2-m)*x ≤ t) :
    let R := (2-m)*x-b+Dt
    b ≤ (2-m)*x+ε ∧ -ε ≤ R ∧ R ≤ 2*t+ε/2 := by
  dsimp
  constructor
  · linarith
  constructor <;> linarith

/-- A state within η of N₀+hE₀=0, with both ratio bounds within ε,
lies between the two affine endpoints after clearing denominators. -/
theorem crossing_bounds (d mNew t x y h η ε : ℚ)
    (lo : -η ≤ -t+(d-1)*x+d*y+h*(mNew*t-2*x))
    (hi : -t+(d-1)*x+d*y+h*(mNew*t-2*x) ≤ η)
    (xy : x ≤ d*y+ε) (yx : y ≤ d*x+ε)
    (dpos : 0 ≤ d) :
    (1-h*mNew)*t ≤ (d*d+d-1-2*h)*x+d*ε+η ∧
    (d-2*h)*x ≤ (1-h*mNew)*t+ε+η := by
  have hmul := mul_le_mul_of_nonneg_left yx dpos
  constructor
  · linarith only [lo, hmul]
  · linarith only [hi, xy]

theorem remove_remainder (p a N N₀ E E₀ R ε η : ℚ)
    (charge : N ≤ N₀-2*R+η) (excess : E ≤ E₀+R+η)
    (low : -ε ≤ R) (p0 : 0 ≤ p) (a0 : 0 ≤ a) (dom : a ≤ 2*p) :
    p*N+a*E ≤ p*N₀+a*E₀+(p+a)*η+(2*p-a)*ε := by
  have hp := mul_le_mul_of_nonneg_left charge p0
  have ha := mul_le_mul_of_nonneg_left excess a0
  have hR := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr dom)
  linarith only [hp,ha,hR]

/-- Sequential legality up to either list's exhaustion suffices. -/
theorem detour_exit (j q cost N cap change : ℚ)
    (minimum : 0 ≤ change)
    (width : change ≤ cost-j)
    (nonnegative : 0 ≤ j)
    (exhausted : cost = N ∨ j = q)
    (negative : N < 0)
    (peak : cost ≤ cap) :
    q ≤ cap := by
  rcases exhausted with h | h <;> linarith

end Prefix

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

end PrefixDensityGraph

namespace PrefixDensityRows

structure Row where
  m : ℕ
  v : ℕ
  h : ℕ

def Row.old (r : Row) : ℚ := (r.m:ℚ)/10000
def Row.target (r : Row) : ℚ := (r.v:ℚ)/10000
def Row.rho (r : Row) : ℚ := (r.h:ℚ)/1000
def Row.d (r : Row) : ℚ := 5-2*r.old
def Row.E (r : Row) (x : ℚ) := r.target-2*x
def Row.B (r : Row) (x : ℚ) := (2-r.old)*x
def Row.J (r : Row) (x : ℚ) := (1-(r.d-1)*x-r.rho*r.E x)/r.d
def Row.lo (r : Row) := (1-r.rho*r.target)/(r.d*r.d+r.d-1-2*r.rho)
def Row.hi (r : Row) := (1-r.rho*r.target)/(r.d-2*r.rho)

def Domain (r : Row) : Prop :=
  r.old < r.target ∧ r.target < 2 ∧ 0 < r.rho ∧ r.rho ≤ 4/5 ∧
  0 < r.d-1-2*r.rho ∧ 0 < 1-r.rho*r.target ∧
  0 < r.lo ∧ r.lo < r.hi ∧ r.hi < 1/2

end PrefixDensityRows

/-!
# Interleaving ordered legal moves in a degree-seven exception

The two input orders are independent. Neither is required to be a peeling
order. A step advances one list or exchanges both heads simultaneously.
-/

namespace PrefixDensityGraph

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

end PrefixDensityGraph

namespace PrefixDensityGraph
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

end PrefixDensityGraph

namespace PrefixDensityGraph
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

end Graph
end PrefixDensityGraph

/-!
# Crossing the density threshold with legal prefixes
-/

namespace PrefixDensityGraph

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An actual pair of legal prefixes crossing a positive threshold, with
overshoot bounded by the sum of the two one-step coefficients. -/
theorem interleave_linear (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {a b : ℕ}
    (ca : Coreless G A) (cb : Coreless G Aᶜ)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (p q c : ℚ) (pp : 0 ≤ p) (pq : 0 ≤ q) (pos : 0 < c)
    (ha : c ≤ p*a) (hb : c ≤ q*b) :
    ∃ x y, x ≤ a ∧ y ≤ b ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
      c ≤ p*x+q*y ∧ p*x+q*y < c+(p+q) := by
  let stop : ℕ → ℕ → Prop := fun x y => c ≤ p*x + q*y
  have start : ¬ stop 0 0 := by simpa [stop] using pos
  have doneA : ∀ j, j ≤ b → stop a j := by
    intro j _
    exact le_trans ha (le_add_of_nonneg_right (mul_nonneg pq (Nat.cast_nonneg j)))
  have doneB : ∀ i, i ≤ a → stop i b := by
    intro i _
    exact le_trans hb (le_add_of_nonneg_left (mul_nonneg pp (Nat.cast_nonneg i)))
  obtain ⟨i,j,x,y,hx,hy,_,hxi,_,hyj,_,first,last,_,_,cl,cr⟩ :=
    interleave_until G reg exc ca cb hp hq stop start doneA doneB
  refine ⟨x,y,hx,hy,cl,cr,last,?_⟩
  have fi : p*(i:ℚ)+q*j < c := lt_of_not_ge first
  have rxi : (x:ℚ) ≤ (i:ℚ)+1 := by exact_mod_cast hxi
  have ryj : (y:ℚ) ≤ (j:ℚ)+1 := by exact_mod_cast hyj
  have pi := mul_le_mul_of_nonneg_left rxi pp
  have qj := mul_le_mul_of_nonneg_left ryj pq
  linarith only [fi,pi,qj]

/-- At any legal state of peeling lists, both relative length estimates
follow from the old weight bounds and nothing probabilistic. -/
theorem crossing_ratios (reg : G.IsRegularOfDegree 7)
    {A : Finset V} {P Q : ℕ → Finset V} {a b x y : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P a) (hq : PrefixChain Aᶜ Q b)
    (hx : x ≤ a) (hy : y ≤ b)
    (cl : Coreless G ((A \ P x) ∪ Q y)) (cr : Coreless G ((A \ P x) ∪ Q y)ᶜ)
    (peelP : isolatedCost G A (P x) ≤ -(x:ℤ))
    (peelQ : isolatedCost G Aᶜ (Q y) ≤ -(y:ℤ))
    (m ε : ℚ)
    (oldP : m*x-ε ≤ (degreeWeight G A (P x):ℚ))
    (oldQ : m*y-ε ≤ (degreeWeight G Aᶜ (Q y):ℚ)) :
    (x:ℚ) ≤ (5-2*m)*y+2*ε ∧ (y:ℚ) ≤ (5-2*m)*x+2*ε := by
  have px : isolatedCost G A (P x) ≤ -((P x).card:ℤ) := by rw [hp.card hx]; exact peelP
  have qy : isolatedCost G Aᶜ (Q y) ≤ -((Q y).card:ℤ) := by rw [hq.card hy]; exact peelQ
  obtain ⟨_,xy,yx⟩ := legal_prefix_balance G reg (hp.subset hx) (hq.subset hy) minA cl cr px qy
  rw [hp.card hx, hq.card hy] at xy yx
  have xy' : (x:ℚ) ≤ 5*(y:ℚ)-2*(degreeWeight G Aᶜ (Q y):ℚ) := by exact_mod_cast xy
  have yx' : (y:ℚ) ≤ 5*(x:ℚ)-2*(degreeWeight G A (P x):ℚ) := by exact_mod_cast yx
  constructor
  · linarith only [xy',oldQ]
  · linarith only [yx',oldP]

/-- The density induction's genuine crossing, with a bounded overshoot.
Taking both lists through rank t suffices as soon as the coefficient on x
dominates the normalized initial deficit. -/
theorem density_crossing (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {t : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P t) (hq : PrefixChain Aᶜ Q t)
    (peelP : ∀ i, i ≤ t → isolatedCost G A (P i) ≤ -(i:ℤ))
    (peelQ : ∀ j, j ≤ t → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (m M rho ε : ℚ)
    (oldP : ∀ i, i ≤ t → m*i-ε ≤ (degreeWeight G A (P i):ℚ))
    (oldQ : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (ht : 0 < t) (hr : 0 ≤ rho) (start : 0 < 1-rho*M)
    (room : 1-rho*M ≤ 5-2*m-1-2*rho) :
    let d := 5-2*m
    let η := d-1-2*rho+d
    ∃ x y, x ≤ t ∧ y ≤ t ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
      0 ≤ -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) ∧
      -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) ≤ η ∧
      (1-rho*M)*t ≤ (d*d+d-1-2*rho)*x+d*(2*ε)+η ∧
      (d-2*rho)*x ≤ (1-rho*M)*t+2*ε+η := by
  let d := 5-2*m
  let p := d-1-2*rho
  let η := p+d
  have nonnegP : 0 ≤ p := le_trans start.le room
  have pd : p ≤ d := by unfold p; linarith only [hr]
  have nonnegD := le_trans nonnegP pd
  have posT : 0 < (t:ℚ) := by exact_mod_cast ht
  have a := mul_le_mul_of_nonneg_right room posT.le
  have b := mul_le_mul_of_nonneg_right (le_trans room pd) posT.le
  obtain ⟨x,y,hx,hy,cl,cr,lo,hi⟩ := interleave_linear G reg exc minA.1 minA.2.1 hp hq
    p d ((1-rho*M)*t) nonnegP nonnegD (mul_pos start posT) a b
  have lo' : 0 ≤ -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) := by
    unfold p at lo
    linarith only [lo]
  have hi' : -(t:ℚ)+(d-1)*x+d*y+rho*(M*t-2*(x:ℚ)) ≤ η := by
    unfold η p
    unfold p at hi
    linarith only [hi]
  obtain ⟨xy,yx⟩ := crossing_ratios G reg minA hp hq hx hy cl cr
    (peelP x hx) (peelQ y hy) m ε (oldP x hx) (oldQ y hy)
  refine ⟨x,y,hx,hy,cl,cr,lo',hi',?_⟩
  have posη : 0 ≤ η := add_nonneg nonnegP nonnegD
  exact crossing_bounds d M t x y rho η (2*ε) ((neg_nonpos.mpr posη).trans lo') hi' xy yx nonnegD

end PrefixDensityGraph

namespace PrefixDensityGraph
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Finite graph form of the shifted interval estimates. The only
geometric input besides the cut and peeling properties is P ⊆ T. The
second bound concerns raw excess; add the number of tree components to
both sides to obtain the positive component excess bound. -/
theorem interval_bounds_graph (reg : G.IsRegularOfDegree 7)
    {A P Q T : Finset V} (minA : MinimumLegal G A)
    (hp : P ⊆ T) (ht : T ⊆ A) (hq : Q ⊆ Aᶜ)
    (after : Coreless G ((A \ P) ∪ Q))
    (opposite : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card : ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card : ℤ))
    (peelT : isolatedCost G A T ≤ -(T.card : ℤ))
    (m M ε : ℚ)
    (oldP : m * P.card - ε ≤ (degreeWeight G A P : ℚ))
    (oldQ : m * Q.card - ε ≤ (degreeWeight G Aᶜ Q : ℚ))
    (baseT : -ε ≤ (degreeWeight G A T : ℚ))
    (test : (degreeWeight G A T : ℚ) ≤ M * T.card)
    (room : (2-m) * P.card ≤ (T.card : ℚ)) :
    let Y := T \ P
    let d := 5 - 2*m
    let R := (2-m) * P.card - (arcs G P Y : ℚ) + (prefixDeficit G A T : ℚ)
    (isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ) ≤
      -(T.card : ℚ) + (d-1)*P.card + d*Q.card - 2*R + 2*ε ∧
    (arcs G Y Y : ℚ) / 2 - (Y.card : ℚ) ≤
      M*T.card - 2*(P.card : ℚ) + R + ε ∧
    (arcs G P Y : ℚ) ≤ (2-m)*P.card + ε ∧
    -ε ≤ R ∧ R ≤ 2*(T.card : ℚ) + ε/2 := by
  let Y := T \ P
  have hpA := hp.trans ht
  have hy : Y ⊆ A \ P := by
    intro x hx
    exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have contact := legal_contacts_graph G reg A P Q hpA hq minA after opposite
    (prefixDeficit G A P) (prefixDeficit G Aᶜ Q)
    (prefix_cost_exact G A P) (prefix_cost_exact G Aᶜ Q)
  have dx : 0 ≤ (prefixDeficit G A P : ℚ) := by
    exact_mod_cast prefix_deficit_nonneg G peelP
  have dy : 0 ≤ (prefixDeficit G Aᶜ Q : ℚ) := by
    exact_mod_cast prefix_deficit_nonneg G peelQ
  have dt : 0 ≤ (prefixDeficit G A T : ℚ) := by
    exact_mod_cast prefix_deficit_nonneg G peelT
  have nZ := (interval_identities_graph G A hp Q).1
  have eZ := (interval_identities_graph G A hp Q).2
  have even := twice_internal_half G Y
  have eInt : (arcs G Y Y : ℤ) - 2*(Y.card : ℤ) =
      2 * (degreeWeight G A T + prefixDeficit G A T - degreeWeight G A P -
        prefixDeficit G A P - (arcs G P Y : ℤ)) := by
    unfold Y at even ⊢
    omega
  have eRat : (arcs G Y Y : ℚ) - 2*(Y.card : ℚ) =
      2 * ((degreeWeight G A T : ℚ) + (prefixDeficit G A T : ℚ) -
        (degreeWeight G A P : ℚ) - (prefixDeficit G A P : ℚ) -
        (arcs G P Y : ℚ)) := by exact_mod_cast eInt
  refine ⟨?_, ?_, ?_⟩
  · apply interval_charge m T.card P.card Q.card (prefixDeficit G A T)
      (prefixDeficit G A P) (prefixDeficit G Aᶜ Q) (arcs G P Y)
      (arcs G Y Q) (arcs G P Q) (degreeWeight G Aᶜ Q)
      ((isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ)) ε
    · exact_mod_cast nZ
    · exact_mod_cast interval_cross_graph G reg hp ht Q
    · exact oldQ
    · exact_mod_cast contact
    · exact dy
  · linarith only [eRat, dx, oldP, test]
  · apply interval_remainder m T.card P.card (degreeWeight G A T)
      (degreeWeight G A P) (prefixDeficit G A T) (prefixDeficit G A P)
      (arcs G P Y) ε oldP
    · exact_mod_cast prefix_boundary_graph G hpA hy
    · exact_mod_cast Nat.zero_le (arcs G P Y)
    · exact dx
    · exact dt
    · exact_mod_cast prefix_degree_graph G ht
    · exact baseT
    · exact room

/-- At a first crossing with overshoot at most η, recover both adjusted
graph bounds and the strict negativity used in the detour argument. -/
theorem interval_crossing_estimates (reg : G.IsRegularOfDegree 7)
    {A P Q T : Finset V} (minA : MinimumLegal G A)
    (hp : P ⊆ T) (ht : T ⊆ A) (hq : Q ⊆ Aᶜ)
    (after : Coreless G ((A \ P) ∪ Q))
    (opposite : Coreless G ((A \ P) ∪ Q)ᶜ)
    (peelP : isolatedCost G A P ≤ -(P.card : ℤ))
    (peelQ : isolatedCost G Aᶜ Q ≤ -(Q.card : ℤ))
    (peelT : isolatedCost G A T ≤ -(T.card : ℤ))
    (m M ε : ℚ)
    (oldP : m * P.card - ε ≤ (degreeWeight G A P : ℚ))
    (oldQ : m * Q.card - ε ≤ (degreeWeight G Aᶜ Q : ℚ))
    (baseT : -ε ≤ (degreeWeight G A T : ℚ))
    (test : (degreeWeight G A T : ℚ) ≤ M * T.card)
    (room : (2-m) * P.card ≤ (T.card : ℚ))
    (ρ η : ℚ)
    (cross : -(T.card : ℚ) + (5-2*m-1)*P.card + (5-2*m)*Q.card +
      ρ * (M*T.card-2*(P.card : ℚ)) ≤ η) :
    let Y := T \ P
    let E₀ := M*T.card - 2*(P.card : ℚ)
    let R := (2-m) * P.card - (arcs G P Y : ℚ) + (prefixDeficit G A T : ℚ)
    (isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ) ≤
      -ρ * E₀ - 2*R + η + 2*ε ∧
    (arcs G Y Y : ℚ) / 2 - (Y.card : ℚ) ≤ E₀ + R + ε ∧
    (arcs G P Y : ℚ) ≤ (2-m)*P.card + ε ∧
    -ε ≤ R ∧ R ≤ 2*(T.card : ℚ) + ε/2 ∧
    (η + 4*ε < ρ*E₀ → isolatedCost G A Y + 2*(arcs G Y Q : ℤ) < 0) := by
  have combined := interval_bounds_graph G reg minA hp ht hq after opposite
    peelP peelQ peelT m M ε oldP oldQ baseT test room
  dsimp only at combined ⊢
  obtain ⟨c, e, b, rlo, rhi⟩ := combined
  refine ⟨?_, e, b, rlo, rhi, ?_⟩
  · linarith only [c, cross]
  · intro margin
    have bound : (isolatedCost G A (T \ P) : ℚ) +
        2 * (arcs G (T \ P) Q : ℚ) < 0 := by
      linarith only [c, cross, rlo, margin]
    exact_mod_cast bound

omit [Fintype V] in
/-- Quantitative form of the remainder cancellation on one shifted
interval. The extra u may cover the number of tree components. -/
theorem interval_weighted_graph (A P Q T : Finset V)
    (p α ρ E₀ R η ε u : ℚ)
    (charge : (isolatedCost G A (T \ P) : ℚ) + 2 * (arcs G (T \ P) Q : ℚ) ≤
      -ρ * E₀ - 2*R + η + 2*ε)
    (edges : (arcs G (T \ P) (T \ P) : ℚ) / 2 - ((T \ P).card : ℚ) ≤ E₀ + R + ε)
    (rlo : -ε ≤ R) (p0 : 0 ≤ p) (α0 : 0 ≤ α) (cap : α ≤ 2*p) :
    let Y := T \ P
    p * ((isolatedCost G A Y : ℚ) + 2 * (arcs G Y Q : ℚ)) +
      α * ((arcs G Y Y : ℚ) / 2 - (Y.card : ℚ) + u) ≤
    (α-p*ρ) * E₀ + p*(η+4*ε) + α*u := by
  have c := mul_le_mul_of_nonneg_left charge p0
  have e := mul_le_mul_of_nonneg_left edges α0
  have rr := mul_le_mul_of_nonneg_left rlo (sub_nonneg.mpr cap)
  dsimp only
  linarith only [c,e,rr]

end PrefixDensityGraph

/-!
# A finite obstruction to the failure of a single density step

This module derives the negative final charge and the necessary peak on
every ordering of the same shifted interval, starting with two peeling lists.
-/

namespace PrefixDensityGraph

open Finset

/-- Sufficient inequalities for a base-to-target row. -/
def GainRow (m M ρ : ℚ) : Prop :=
  let d := 5-2*m
  0 ≤ m ∧ 1/100 ≤ ρ ∧ 0 < 1-ρ*M ∧
  1-ρ*M ≤ d-1-2*ρ ∧
  1/40 ≤ (d-2*ρ)-2*(1-ρ*M) ∧ 7/10 ≤ M*(d-2*ρ)-2*(1-ρ*M)

/-- The upper bound on the prefix rank leaves room for a linearly negative
cost even with both the finite overshoot and an additive weight error. -/
theorem crossing_margin (m M ρ ε t x : ℚ) (row : GainRow m M ρ)
    (he : 0 ≤ ε) (large : 10000*(ε+3) ≤ t) (hx : 0 ≤ x)
    (bound : (5-2*m-2*ρ)*x ≤ (1-ρ*M)*t+2*ε+(5-2*m-1-2*ρ+(5-2*m))) :
    2*x < t ∧ (2-m)*x ≤ t ∧ t/10 ≤ M*t-2*x ∧
    (5-2*m-1-2*ρ+(5-2*m))+4*ε < ρ*(M*t-2*x) := by
  obtain ⟨hm,hρ,start,room,wide,deep⟩ := row
  have ht : 0 < t := by linarith only [he,large]
  have pos : 0 < 5-2*m-2*ρ := by linarith only [start,room]
  have wide' := mul_le_mul_of_nonneg_right wide ht.le
  have deep' := mul_le_mul_of_nonneg_right deep ht.le
  have less : 2*x < t := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h pos.le
    linarith only [this,bound,wide',hm,hρ,large,he]
  have enough : t/10 ≤ M*t - 2*x := by
    have upper : 5-2*m-2*ρ ≤ 5 := by linarith only [hm,hρ]
    have scale := mul_le_mul_of_nonneg_right upper ht.le
    by_contra! h
    have := mul_lt_mul_of_pos_left h pos
    linarith only [this,bound,deep',scale,hm,hρ,large,he]
  have cost := mul_le_mul_of_nonneg_left enough (show 0 ≤ ρ by linarith only [hρ])
  have margin := mul_le_mul_of_nonneg_right hρ ht.le
  refine ⟨less,?_,enough,?_⟩
  · have := mul_nonneg hm hx
    linarith only [this,less]
  · linarith only [cost,margin,large,he,hm,hρ]

variable {V : Type} [DecidableEq V]

theorem PrefixChain.ambient {Y A : Finset V} {S : ℕ → Finset V} {n : ℕ}
    (hs : PrefixChain Y S n) (su : Y ⊆ A) :
    PrefixChain A S n := by
  refine ⟨hs.1,?_⟩
  intro i hi
  obtain ⟨v,hv,un,eq⟩ := hs.2 i hi
  exact ⟨v,su hv,un,eq⟩

theorem PrefixChain.final_set {Y : Finset V} {S : ℕ → Finset V}
    (hs : PrefixChain Y S Y.card) : S Y.card = Y :=
  eq_of_subset_of_card_le (hs.subset le_rfl) (hs.card le_rfl).ge

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A failed density step forces a single interval with the required edge,
charge and contact estimates. The last conclusion quantifies over every
ordering of this interval, including any proposed Gaussian reordering. -/
theorem density_obstruction (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} {P Q : ℕ → Finset V} {t : ℕ}
    (minA : MinimumLegal G A)
    (hp : PrefixChain A P t) (hq : PrefixChain Aᶜ Q t)
    (peelP : ∀ i, i ≤ t → isolatedCost G A (P i) ≤ -(i:ℤ))
    (peelQ : ∀ j, j ≤ t → isolatedCost G Aᶜ (Q j) ≤ -(j:ℤ))
    (m M ρ ε : ℚ) (row : GainRow m M ρ)
    (he : 0 ≤ ε) (large : 10000*(ε+3) ≤ (t:ℚ))
    (oldP : ∀ i, i ≤ t → m*i-ε ≤ (degreeWeight G A (P i):ℚ))
    (oldQ : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (test : (degreeWeight G A (P t):ℚ) ≤ M*t) :
    let d := 5-2*m
    let η := d-1-2*ρ+d
    ∃ x y, x ≤ t ∧ y ≤ t ∧ 2*x < t ∧
      Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
      0 ≤ -(t:ℚ)+(d-1)*x+d*y+ρ*(M*t-2*(x:ℚ)) ∧
      -(t:ℚ)+(d-1)*x+d*y+ρ*(M*t-2*(x:ℚ)) ≤ η ∧
      (1-ρ*M)*t ≤ (d*d+d-1-2*ρ)*x+d*(2*ε)+η ∧
      (d-2*ρ)*x ≤ (1-ρ*M)*t+2*ε+η ∧
      let Y := P t \ P x
      let E₀ := M*t-2*(x:ℚ)
      let R := (2-m)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
      (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤ -ρ*E₀-2*R+η+2*ε ∧
      (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ E₀+R+ε ∧
      (arcs G (P x) Y:ℚ) ≤ (2-m)*x+ε ∧
      -ε ≤ R ∧ R ≤ 2*(t:ℚ)+ε/2 ∧
      isolatedCost G A Y + 2*(arcs G Y (Q y):ℤ) < 0 ∧
      ∀ S : ℕ → Finset V, PrefixChain Y S Y.card →
        ∃ i ≤ Y.card, (y:ℤ) ≤ isolatedCost G A (S i) + 2*(arcs G (S i) (Q y):ℤ) := by
  have ht : 0 < t := by
    have : 0 < (t:ℚ) := by linarith only [large,he]
    exact_mod_cast this
  have hm := row.1
  have hr := row.2.1
  obtain ⟨x,y,hx,hy,cl,cr,lo,hi,xlo,xhi⟩ :=
    density_crossing G reg exc minA hp hq peelP peelQ m M ρ ε oldP oldQ ht
      (by linarith only [hr]) row.2.2.1 row.2.2.2.1
  obtain ⟨half,room,_,margin⟩ :=
    crossing_margin m M ρ ε t x row he large (Nat.cast_nonneg _) xhi
  have cx := hp.card hx
  have cy := hq.card hy
  have ct := hp.card (le_refl t)
  have base : -ε ≤ (degreeWeight G A (P t):ℚ) := by
    have n := mul_nonneg hm (Nat.cast_nonneg t)
    linarith only [n,oldP t le_rfl]
  let η := 5-2*m-1-2*ρ+(5-2*m)
  have estimates := interval_crossing_estimates G reg minA
    (hp.mono hx le_rfl) (hp.subset le_rfl) (hq.subset hy) cl cr
    (by rw [cx]; exact peelP x hx) (by rw [cy]; exact peelQ y hy)
    (by rw [ct]; exact peelP t le_rfl) m M ε
    (by rw [cx]; exact oldP x hx) (by rw [cy]; exact oldQ y hy) base
    (by rw [ct]; exact test) (by rw [cx,ct]; exact room)
    ρ η (by rw [cx,cy,ct]; exact hi)
  dsimp only at estimates
  rw [cx,ct] at estimates
  obtain ⟨charge,edges,contact,rlo,rhi,neg⟩ := estimates
  have negative := neg margin
  refine ⟨x,y,hx,hy,by exact_mod_cast half,cl,cr,lo,hi,xlo,xhi,
    charge,edges,contact,rlo,rhi,negative,?_⟩
  intro S hs
  apply required_peak G reg exc minA
    (hs.ambient (sdiff_subset.trans (hp.subset (le_refl t)))) (hq.truncate hy)
    (fun j hj => peelQ j (hj.trans hy))
  rw [hs.final_set]
  exact negative

end PrefixDensityGraph

namespace PrefixDensityGraph
open Finset PrefixDensityRows

abbrev OrderTest := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj], Finset V → (ℕ → Finset V) → Prop

def HasOrders (Good : OrderTest) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A → ∃ P, Peels G A P ∧ Good G A P

/-- Every selected order obeys the same bound at every eligible rank.
One integer serves both as the absolute loss and the scale divisor. -/
def GoodDensity (Good : OrderTest) (m : ℚ) : Prop :=
  ∃ B : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A → ∀ P, Peels G A P → Good G A P →
      ∀ i, i ≤ A.card → i*B ≤ Fintype.card V →
        m*i-B ≤ (degreeWeight G A (P i):ℚ)

theorem prefix_floor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} (minA : MinimumLegal G A)
    {P : ℕ → Finset V} (hp : Peels G A P) (i : ℕ) (hi : i ≤ A.card) :
    -4 ≤ (degreeWeight G A (P i):ℚ) := by
  by_cases hz : i = 0
  · subst i
    simp [hp.1.1,degreeWeight,arcs]
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by
    have := card_le_univ A
    omega)
  exact_mod_cast uniform_weight_floor G reg exc minA (hp.1.subset hi)

theorem good_initial (Good : OrderTest) : GoodDensity Good 0 := by
  refine ⟨4,?_⟩
  intro V _ _ G _ reg exc A minA P hp _ i hi _
  simpa using prefix_floor G reg exc minA hp i hi

/-- The local hypotheses available to a detour construction. In particular
this specifies the permitted additive errors and the interval charge. -/
def CrossingData {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (P Q : ℕ → Finset V) (r : Row) (B t x y : ℕ) : Prop :=
  let d := r.d
  let η := d-1-2*r.rho+d
  let Y := P t \ P x
  let E₀ := r.target*t-2*(x:ℚ)
  let R := (2-r.old)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
  x ≤ t ∧ y ≤ t ∧ 2*x < t ∧
  Coreless G ((A \ P x) ∪ Q y) ∧ Coreless G ((A \ P x) ∪ Q y)ᶜ ∧
  0 ≤ -(t:ℚ)+(d-1)*x+d*y+r.rho*E₀ ∧
  -(t:ℚ)+(d-1)*x+d*y+r.rho*E₀ ≤ η ∧
  (1-r.rho*r.target)*t ≤ (d*d+d-1-2*r.rho)*x+d*(2*B)+η ∧
  (d-2*r.rho)*x ≤ (1-r.rho*r.target)*t+2*B+η ∧
  (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤ -r.rho*E₀-2*R+η+2*B ∧
  (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ E₀+R+B ∧
  (arcs G (P x) Y:ℚ) ≤ (2-r.old)*x+B ∧
  -(B:ℚ) ≤ R ∧ R ≤ 2*(t:ℚ)+(B:ℚ)/2 ∧
  isolatedCost G A Y + 2*(arcs G Y (Q y):ℤ) < 0

/-- At each fixed old error budget B, for large enough t and n/t the
numerical data of a crossing permit an order with peak strictly below y.
This assertion still requires the analytic argument. -/
def LowPeakAt (Good : OrderTest) (r : Row) : Prop :=
  ∀ B : ℕ, ∃ L : ℕ,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 7 → (¬ ∃ S, Friendly G S) →
    ∀ A, MinimumLegal G A →
    ∀ P Q, Peels G A P → Peels G Aᶜ Q → Good G A P → Good G Aᶜ Q →
    ∀ t, L ≤ t → t*L ≤ Fintype.card V → t ≤ A.card → t ≤ Aᶜ.card →
    (∀ i, i ≤ t → r.old*i-B ≤ (degreeWeight G A (P i):ℚ)) →
    (∀ j, j ≤ t → r.old*j-B ≤ (degreeWeight G Aᶜ (Q j):ℚ)) →
    ∀ x y, CrossingData G A P Q r B t x y →
      let Y := P t \ P x
      ∃ S : ℕ → Finset V, PrefixChain Y S Y.card ∧
        ∀ i, i ≤ Y.card →
          isolatedCost G A (S i) + 2*(arcs G (S i) (Q y):ℤ) < (y:ℤ)

/-- Compare the two orders of the same interval. The width obstruction
supplies a prefix with cost at least y in the proposed cheaper order. -/
theorem step_at_rank {r : Row} (hrow : GainRow r.old r.target r.rho)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    {A : Finset V} (minA : MinimumLegal G A) {P Q : ℕ → Finset V}
    (hp : Peels G A P) (hq : Peels G Aᶜ Q)
    (B t : ℕ) (large : 10000*(B+3) ≤ t) (ta : t ≤ A.card) (tb : t ≤ Aᶜ.card)
    (oldP : ∀ i, i ≤ t → r.old*i-B ≤ (degreeWeight G A (P i):ℚ))
    (oldQ : ∀ j, j ≤ t → r.old*j-B ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (cheap : ∀ x y, CrossingData G A P Q r B t x y →
      let Y := P t \ P x
      ∃ S : ℕ → Finset V, PrefixChain Y S Y.card ∧
        ∀ i, i ≤ Y.card →
          isolatedCost G A (S i) + 2*(arcs G (S i) (Q y):ℤ) < (y:ℤ)) :
    r.target*t < (degreeWeight G A (P t):ℚ) := by
  by_contra! test
  obtain ⟨x,y,hx,hy,half,cl,cr,lo,hi,xlo,xhi,cost,edges,contacts,rlo,rhi,neg,peak⟩ :=
    density_obstruction G reg exc minA (hp.1.truncate ta) (hq.1.truncate tb)
      (fun i hi => hp.2 i (hi.trans ta)) (fun j hj => hq.2 j (hj.trans tb))
      r.old r.target r.rho B hrow (Nat.cast_nonneg _) (by exact_mod_cast large)
      oldP oldQ test
  obtain ⟨S,hs,low⟩ := cheap x y
    ⟨hx,hy,half,cl,cr,lo,hi,xlo,xhi,cost,edges,contacts,rlo,rhi,neg⟩
  obtain ⟨i,hi,high⟩ := peak S hs
  exact (low i hi).not_ge high

/-- Pass between consecutive weights at finite scales. Small ranks are
paid for by increasing the next absolute loss. -/
theorem advance_density {Good : OrderTest} (orders : HasOrders Good) (r : Row)
    (hrow : GainRow r.old r.target r.rho) (domain : Domain r)
    (detours : LowPeakAt Good r) (prev : GoodDensity Good r.old) :
    GoodDensity Good r.target := by
  obtain ⟨B,wt⟩ := prev
  obtain ⟨L,cheap⟩ := detours B
  let T := 10000*(B+3)+L
  let B' := 2*T+5
  refine ⟨B',?_⟩
  intro V _ _ G _ reg exc A minA P hp goodP t ta space
  by_cases small : t < T
  · have floor := prefix_floor G reg exc minA hp t ta
    have cap := mul_le_mul_of_nonneg_right domain.2.1.le (Nat.cast_nonneg t)
    have loss : 2*(t:ℚ)+4 ≤ (B':ℚ) := by
      exact_mod_cast (show 2*t+4 ≤ B' by unfold B'; omega)
    linarith only [cap,loss,floor]
  have large : 10000*(B+3) ≤ t := by unfold T at small; omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by have := card_le_univ A; omega)
  have cb := minimum_compl G minA
  have bs : 5 ≤ B' := by unfold B'; omega
  have tb : t ≤ Aᶜ.card := by
    have := shore_size G reg exc cb
    have h := (Nat.mul_le_mul_left t bs).trans space
    omega
  obtain ⟨Q,hq,goodQ⟩ := orders V G reg exc Aᶜ cb
  have bB : B ≤ B' := by unfold B' T; omega
  have bL : L ≤ B' := by unfold B' T; omega
  have scale : L ≤ t := by unfold T at small; omega
  have prevSpace (i : ℕ) (hi : i ≤ t) : i*B ≤ Fintype.card V :=
    (Nat.mul_le_mul hi bB).trans space
  have oldP (i : ℕ) (hi : i ≤ t) :=
    wt V G reg exc A minA P hp goodP i (hi.trans ta) (prevSpace i hi)
  have oldQ (j : ℕ) (hj : j ≤ t) :=
    wt V G reg exc Aᶜ cb Q hq goodQ j (hj.trans tb) (prevSpace j hj)
  have step := step_at_rank hrow G reg exc minA hp hq B t large ta tb oldP oldQ
    (cheap V G reg exc A minA P Q hp hq goodP goodQ t scale
      ((Nat.mul_le_mul_left t bL).trans space) ta tb oldP oldQ)
  linarith only [step,Nat.cast_nonneg (α := ℚ) B']

end PrefixDensityGraph

/-!
# Chunked peeling orders with few terminals

At a block boundary of size s, choose the largest k with k² ≤ s+1 and
8^(k+3)(s+1) < n, falling back to a singleton if there is no positive k.
A complete block adds at most one terminal. An incomplete block has length
at most 7 sqrt(s+1). These two estimates hold for the same order at all
prefix lengths.
-/

namespace PrefixDensityGraph
open Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The indices whose new vertex has no later neighbor before the cutoff. -/
noncomputable def terminalIndices (P : ℕ → Finset V) (t : ℕ) : Finset ℕ := by
  classical
  exact (range t).filter fun i => ∃ v ∈ P (i+1), v ∉ P i ∧
    ∀ w ∈ P t, w ∉ P (i+1) → ¬ G.Adj v w

theorem mem_terminals {P : ℕ → Finset V} {i t : ℕ} :
    i ∈ terminalIndices G P t ↔ i < t ∧ ∃ v ∈ P (i+1), v ∉ P i ∧
      ∀ w ∈ P t, w ∉ P (i+1) → ¬ G.Adj v w := by
  classical
  simp only [terminalIndices,mem_filter,mem_range]

theorem terminals_le (P : ℕ → Finset V) (t : ℕ) :
    (terminalIndices G P t).card ≤ t := by
  unfold terminalIndices
  exact (card_filter_le _ _).trans (card_range _).le

theorem terminals_unchanged {P Q : ℕ → Finset V} {s t : ℕ}
    (same : ∀ i ≤ s, Q i = P i) (ht : t ≤ s) :
    terminalIndices G Q t = terminalIndices G P t := by
  ext i
  rw [mem_terminals,mem_terminals]
  by_cases hi : i < t
  · rw [same i (by omega),same (i+1) (by omega),same t ht]
  · simp [hi]

theorem terminals_earlier {A : Finset V} {P : ℕ → Finset V} {n s t i : ℕ}
    (hp : PrefixChain A P n) (hs : s ≤ t) (ht : t ≤ n) (hi : i < s)
    (later : i ∈ terminalIndices G P t) : i ∈ terminalIndices G P s := by
  obtain ⟨_,v,hv,hv',clear⟩ := (mem_terminals G).mp later
  exact (mem_terminals G).mpr ⟨hi,v,hv,hv',fun w hw => clear w (hp.mono hs ht hw)⟩

theorem terminals_increment {A : Finset V} {P : ℕ → Finset V} {n s t : ℕ}
    (hp : PrefixChain A P n) (hs : s ≤ t) (ht : t ≤ n) :
    (terminalIndices G P t).card ≤ (terminalIndices G P s).card + (t-s) := by
  have incl : terminalIndices G P t ⊆ terminalIndices G P s ∪ (range t \ range s) := by
    intro i hi
    by_cases h : i < s
    · exact mem_union.mpr (Or.inl (terminals_earlier G hp hs ht h hi))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr
        ⟨mem_range.mpr ((mem_terminals G).mp hi).1,mt mem_range.mp h⟩))
  have h := (card_le_card incl).trans (card_union_le _ _)
  rwa [card_sdiff_of_subset (range_mono hs),card_range,card_range] at h

/-- The chain has a low remaining degree at each removal. -/
def Removes (A : Finset V) (P : ℕ → Finset V) (n : ℕ) : Prop :=
  ∀ i, i < n → ∃ v ∈ A, v ∉ P i ∧ P (i+1) = insert v (P i) ∧ into G v (A \ P i) ≤ 3

/-- A completed block has a later neighbor for every vertex except the last. -/
def LinkedBlock (P : ℕ → Finset V) (n : ℕ) : Prop :=
  ∀ i, i+1 < n → ∀ v ∈ P (i+1), v ∉ P i → ∃ w ∈ P n, w ∉ P (i+1) ∧ G.Adj v w

def appendBlock (P C : ℕ → Finset V) (s i : ℕ) : Finset V :=
  if i ≤ s then P i else P s ∪ C (i-s)

theorem append_before {P C : ℕ → Finset V} {s i : ℕ} (hi : i ≤ s) :
    appendBlock P C s i = P i := if_pos hi

theorem append_after {A : Finset V} {P C : ℕ → Finset V} {s m i : ℕ}
    (hc : PrefixChain (A \ P s) C m) (hi : s ≤ i) :
    appendBlock P C s i = P s ∪ C (i-s) := by
  rcases eq_or_lt_of_le hi with h | h
  · subst i
    simp [appendBlock,hc.1]
  · exact if_neg (by omega)

theorem append_removes {A : Finset V} {P C : ℕ → Finset V} {s m : ℕ}
    (ps : Removes G A P s) (hc : PrefixChain (A \ P s) C m)
    (cs : Removes G (A \ P s) C m) :
    Removes G A (appendBlock P C s) (s+m) := by
  intro i hi
  by_cases h : i < s
  · rw [append_before h.le,append_before (show i+1 ≤ s by omega)]
    exact ps i h
  have si : s ≤ i := by omega
  rw [append_after hc si,append_after hc (show s ≤ i+1 by omega)]
  obtain ⟨v,vin,fresh,next,low⟩ := cs (i-s) (by omega)
  obtain ⟨va,vp⟩ := mem_sdiff.mp vin
  refine ⟨v,va,by simp [vp,fresh],?_,?_⟩
  · rw [show i+1-s = i-s+1 by omega,next]
    ext u
    by_cases he : u = v
    · subst u; simp
    · simp [he]
  · have diff : A \ (P s ∪ C (i-s)) = (A \ P s) \ C (i-s) := by
      ext u
      simp only [mem_sdiff,mem_union,not_or, and_assoc]
    rw [diff]
    exact low

theorem append_chain {A : Finset V} {P C : ℕ → Finset V} {s m : ℕ}
    (hp : PrefixChain A P s)
    (rm : Removes G A (appendBlock P C s) (s+m)) :
    PrefixChain A (appendBlock P C s) (s+m) := by
  refine ⟨by rw [append_before (Nat.zero_le _),hp.1],?_⟩
  intro i hi
  obtain ⟨v,hv,hn,eq,_⟩ := rm i hi
  exact ⟨v,hv,hn,eq⟩

theorem append_terminal_bound {A : Finset V} {P C : ℕ → Finset V} {s m : ℕ}
    (hc : PrefixChain (A \ P s) C m) (linked : LinkedBlock G C m)
    (next : PrefixChain A (appendBlock P C s) (s+m)) :
    (terminalIndices G (appendBlock P C s) (s+m)).card ≤
      (terminalIndices G P s).card + 1 := by
  let Q := appendBlock P C s
  have old : terminalIndices G Q s = terminalIndices G P s :=
    terminals_unchanged G (fun _ hi => append_before hi) le_rfl
  have incl : terminalIndices G Q (s+m) ⊆ insert (s+m-1) (terminalIndices G P s) := by
    intro i hi
    by_cases h : i < s
    · have he := terminals_earlier G next (Nat.le_add_right s m) le_rfl h hi
      exact mem_insert.mpr (Or.inr (old ▸ he))
    obtain ⟨hit,v,hv,hn,no⟩ := (mem_terminals G).mp hi
    by_cases last : i = s+m-1
    · exact mem_insert.mpr (Or.inl last)
    have eq (j : ℕ) (hj : s ≤ j) : Q j = P s ∪ C (j-s) := append_after hc hj
    rw [eq (i+1) (by omega),show i+1-s = i-s+1 by omega] at hv
    rw [eq i (by omega)] at hn
    have np : v ∉ P s := fun p => hn (mem_union.mpr (Or.inl p))
    have vc : v ∈ C (i-s+1) := (mem_union.mp hv).resolve_left np
    have vn : v ∉ C (i-s) := fun p => hn (mem_union.mpr (Or.inr p))
    obtain ⟨w,wm,wn,adj⟩ := linked (i-s) (by omega) v vc vn
    have wp := (mem_sdiff.mp (hc.subset le_rfl wm)).2
    have win : w ∈ Q (s+m) := by
      rw [eq _ (by omega),Nat.add_sub_cancel_left]
      exact mem_union.mpr (Or.inr wm)
    have fresh : w ∉ Q (i+1) := by
      rw [eq _ (by omega),show i+1-s = i-s+1 by omega]
      simp [wp,wn]
    exact (no w win fresh adj).elim
  exact (card_le_card incl).trans (card_insert_le _ _)

/-- Choose the largest block scale satisfying both constraints. Scale one
is always allowed, in which case a single available vertex suffices. -/
theorem choose_block_scale (n s : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k*k ≤ s+1 ∧ (k=1 ∨ 8^(k+3)*(s+1) < n) ∧
    ∀ h : ℕ, 0 < h → (2*h)*(2*h) ≤ s+1 → 8^(2*h+3)*(s+1) < n → 2*h ≤ k := by
  let ok : ℕ → Prop := fun k => k*k ≤ s+1 ∧ (k=1 ∨ 8^(k+3)*(s+1) < n)
  have _ : DecidablePred ok := fun k => by unfold ok; infer_instance
  have fit : 1 ≤ s+1 := by omega
  have one : ok 1 := ⟨by omega,Or.inl rfl⟩
  have best := Nat.findGreatest_spec fit one
  refine ⟨Nat.findGreatest ok (s+1),Nat.le_findGreatest fit one,best.1,best.2,?_⟩
  intro h hh sq room
  have hl : 2*h ≤ s+1 := by
    have le := Nat.mul_le_mul_left (2*h) (show 1 ≤ 2*h by omega)
    rw [Nat.mul_one] at le
    exact le.trans sq
  exact Nat.le_findGreatest hl (show ok (2*h) from ⟨sq,Or.inr room⟩)

/-- Contribution of a completed block to the running terminal count. -/
theorem finish_arithmetic (s m h a b : ℕ)
    (count : a ≤ s) (old : 2*h*a ≤ s+8*h^3)
    (new : b ≤ a+1) (wide : (2*h)*(2*h) ≤ s+1 → 2*h ≤ m) :
    2*h*b ≤ s+m+8*h^3 := by
  by_cases large : (2*h)*(2*h) ≤ s+1
  · have step := wide large
    have inv := Nat.mul_le_mul_left (2*h) new
    rw [Nat.mul_add,Nat.mul_one] at inv
    omega
  have inv := Nat.mul_le_mul_left (2*h) (show b ≤ (2*h)*(2*h) by omega)
  rw [show 2*h*(2*h*(2*h)) = 8*h^3 by ring] at inv
  omega

/-- A final incomplete block can contribute at most 7 sqrt(t) terminals. -/
theorem partial_arithmetic (s t h k m a b : ℕ)
    (before : s < t) (big : 1000*(h+1)^3 ≤ t)
    (sq : k*k ≤ s+1) (len : m ≤ 7*k)
    (old : 2*h*a ≤ s+8*h^3) (new : b ≤ a+m) :
    h*b ≤ t := by
  have small : 2*(2*h*m) ≤ t := by
    have sqt : k*k ≤ t := by omega
    have room : 784*h*h ≤ t := by
      nlinarith only [big,Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]
    have mul := Nat.mul_le_mul_left (2*(2*h)) len
    have gap : 28*h*k ≤ t := by
      rcases le_total k (28*h) with le | le
      · have := Nat.mul_le_mul_left (28*h) le
        nlinarith only [this,room]
      · exact (Nat.mul_le_mul_right k le).trans sqt
    nlinarith only [mul,gap]
  have loss : 2*(8*h^3) ≤ t := by
    nlinarith only [big,Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]
  have mul := Nat.mul_le_mul_left h new
  rw [Nat.mul_add] at mul
  rw [Nat.mul_assoc] at old
  rw [Nat.mul_assoc (2:ℕ) h m] at small
  omega

variable [Fintype V]

/-- The deterministic terminal bound on every sufficiently long prefix. -/
def FewThrough (P : ℕ → Finset V) (s : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → ∀ t ≤ s, 1000*(h+1)^3 ≤ t →
    8^(2*h+3)*t < Fintype.card V → h*(terminalIndices G P t).card ≤ t

def FewTerminals {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (A : Finset W) (P : ℕ → Finset W) : Prop :=
  Removes H A P A.card ∧ FewThrough H P A.card

def BlockBound (P : ℕ → Finset V) (s : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → 8^(2*h+3)*s < Fintype.card V →
    2*h*(terminalIndices G P s).card ≤ s+8*h^3

theorem extend_bound {A : Finset V} {P C : ℕ → Finset V} {k s m : ℕ}
    (hc : PrefixChain (A \ P s) C m)
    (linked : LinkedBlock G C m) (next : PrefixChain A (appendBlock P C s) (s+m))
    (old : BlockBound G P s) (few : FewThrough G P s)
    (hk : 0 < k) (sq : k*k ≤ s+1)
    (wide : ∀ h : ℕ, 0 < h → (2*h)*(2*h) ≤ s+1 →
      8^(2*h+3)*(s+1) < Fintype.card V → 2*h ≤ k)
    (lenlo : k ≤ m) (lenhi : m ≤ 7*k) :
    BlockBound G (appendBlock P C s) (s+m) ∧
    FewThrough G (appendBlock P C s) (s+m) := by
  let Q := appendBlock P C s
  have eq : ∀ i ≤ s, Q i = P i := fun i hi => append_before hi
  constructor
  · intro h hh space
    have space0 := lt_of_le_of_lt (Nat.mul_le_mul_left _
      (show s ≤ s+m by omega)) space
    have space1 := lt_of_le_of_lt (Nat.mul_le_mul_left _
      (show s+1 ≤ s+m by omega)) space
    exact finish_arithmetic _ _ _ _ _ (terminals_le G P s) (old h hh space0)
      (append_terminal_bound G hc linked next) (fun big => (wide h hh big space1).trans lenlo)
  · intro h hh t ht big space
    by_cases hts : t ≤ s
    · rw [terminals_unchanged G eq hts]
      exact few h hh t hts big space
    have space0 := lt_of_le_of_lt (Nat.mul_le_mul_left _
      (show s ≤ t by omega)) space
    have inc := terminals_increment G next (show s ≤ t by omega) ht
    have oldEq : terminalIndices G (appendBlock P C s) s = terminalIndices G P s :=
      terminals_unchanged G eq le_rfl
    rw [oldEq] at inc
    exact partial_arithmetic s t h k m _ _ (by omega) big sq lenhi (old h hh space0)
      (inc.trans (Nat.add_le_add_left (by omega) _))

/-- Input required from the single-block construction. -/
def BlockSupply (A : Finset V) : Prop :=
  ∀ S : Finset V, S ⊆ A → ∀ k : ℕ, 0 < k →
    8^(k+3)*(S.card+1) < Fintype.card V →
    ∃ (m : ℕ) (C : ℕ → Finset V), k ≤ m ∧ m ≤ 7*k ∧
      PrefixChain (A \ S) C m ∧ Removes G (A \ S) C m ∧ LinkedBlock G C m

omit [Fintype V] in
theorem singleton_block {R : Finset V} (hr : Coreless G R) (ne : R.Nonempty) :
    ∃ (m : ℕ) (C : ℕ → Finset V), 1 ≤ m ∧ m ≤ 7*1 ∧
      PrefixChain R C m ∧ Removes G R C m ∧ LinkedBlock G C m := by
  have low : ∃ v ∈ R, into G v R ≤ 3 := by
    by_contra! all
    exact hr R Subset.rfl ⟨ne,fun v hv => all v hv⟩
  obtain ⟨v,hv,bound⟩ := low
  let C : ℕ → Finset V := fun i => if i=0 then ∅ else {v}
  refine ⟨1,C,le_rfl,by decide,⟨rfl,?_⟩,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨v,hv,notMem_empty _,rfl⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨v,hv,notMem_empty _,rfl,by simpa [C] using bound⟩
  · intro i hi
    omega

omit [Fintype V] in
theorem removes_cost {A : Finset V} {P : ℕ → Finset V} {s : ℕ}
    (hp : PrefixChain A P s) (rm : Removes G A P s) :
    ∀ i, i ≤ s → isolatedCost G A (P i) ≤ -(i:ℤ) := by
  intro i hi
  induction i with
  | zero => simp [hp.1,isolatedCost,arcs]
  | succ i ih =>
    obtain ⟨v,_,fresh,eq,low⟩ := rm i hi
    have prev := ih (by omega)
    rw [eq,peeling_step_cost G (hp.subset (by omega)) fresh]
    omega

/-- Extend the prefix by one scheduled block and update the simultaneous
bounds for every natural h. -/
theorem extend_block {A : Finset V} (ca : Coreless G A) (supply : BlockSupply G A)
    {P : ℕ → Finset V} {s : ℕ} (hs : s < A.card)
    (hp : PrefixChain A P s) (pr : Removes G A P s)
    (old : BlockBound G P s) (few : FewThrough G P s) :
    ∃ (u : ℕ) (Q : ℕ → Finset V), s < u ∧ u ≤ A.card ∧ PrefixChain A Q u ∧
      Removes G A Q u ∧ BlockBound G Q u ∧ FewThrough G Q u := by
  have sub := hp.subset (le_refl s)
  have size := hp.card (le_refl s)
  obtain ⟨k,hk,sq,req,wide⟩ := choose_block_scale (Fintype.card V) s
  have available : ∃ (m : ℕ) (C : ℕ → Finset V), k ≤ m ∧ m ≤ 7*k ∧
      PrefixChain (A \ P s) C m ∧ Removes G (A \ P s) C m ∧ LinkedBlock G C m := by
    rcases req with small | enough
    · subst k
      have ne : (A \ P s).Nonempty := by
        apply sdiff_nonempty.mpr
        intro incl
        have := card_le_card incl
        omega
      exact singleton_block G (coreless_mono G ca sdiff_subset) ne
    · exact supply _ sub k hk (by rw [size]; exact enough)
  obtain ⟨m,C,lenlo,lenhi,hc,cr,linked⟩ := available
  have rm := append_removes G pr hc cr
  have next := append_chain G hp rm
  have bound := card_le_card (next.subset le_rfl)
  rw [next.card le_rfl] at bound
  exact ⟨s+m,appendBlock P C s,by omega,bound,next,rm,
    extend_bound G hc linked next old few hk sq wide lenlo lenhi⟩

/-- The same peeling order satisfies the terminal estimates at every
eligible scale. The induction is over target output size and can overshoot
while finishing a block. -/
theorem chunk_order {A : Finset V} (ca : Coreless G A) (supply : BlockSupply G A) :
    ∃ P, Peels G A P ∧ FewTerminals G A P := by
  have reach (u : ℕ) (hu : u ≤ A.card) :
      ∃ (s : ℕ) (P : ℕ → Finset V), u ≤ s ∧ s ≤ A.card ∧ PrefixChain A P s ∧
        Removes G A P s ∧ BlockBound G P s ∧ FewThrough G P s := by
    induction u with
    | zero =>
      refine ⟨0,fun _ => ∅,le_rfl,Nat.zero_le _,⟨rfl,by intro i hi; omega⟩,
        by intro i hi; omega,?_,?_⟩
      · intro h _ _
        have z := terminals_le G (fun _ => ∅) 0
        rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
        exact Nat.zero_le _
      · intro h _ t ht _ _
        have z := (terminals_le G (fun _ => ∅) t).trans ht
        rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero]
        exact Nat.zero_le _
    | succ u ih =>
      obtain ⟨s,P,lo,hi,hp,pr,old,few⟩ := ih (by omega)
      by_cases enough : u+1 ≤ s
      · exact ⟨s,P,enough,hi,hp,pr,old,few⟩
      obtain ⟨t,Q,h,rest⟩ := extend_block G ca supply (by omega : s < A.card) hp pr old few
      exact ⟨t,Q,by omega,rest⟩
  obtain ⟨s,P,lo,hi,hp,pr,_,few⟩ := reach A.card le_rfl
  obtain rfl : s = A.card := by omega
  exact ⟨P,⟨hp,removes_cost G hp pr⟩,pr,few⟩

end PrefixDensityGraph

/-!
# A small peeling block with one terminal vertex

The closure under union below avoids picking an orientation in advance.
A vertex is hard if every peelable set containing it has at least k
vertices. A minimal set exposing a hard vertex has no other terminal,
since deleting such a terminal would leave a shorter valid peeling.
-/

namespace PrefixDensityGraph
open Finset

variable {V : Type} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Peel exactly the vertices of the indicated set off the fixed
residual shore R, allowing at most three remaining neighbors per step. -/
inductive Removable (R : Finset V) : Finset V → Prop where
  | nil : Removable R ∅
  | snoc {B : Finset V} {v : V} (prev : Removable R B)
      (hv : v ∈ R) (fresh : v ∉ B) (low : into G v (R \ B) ≤ 3) :
      Removable R (insert v B)

section Removing

variable {R B C : Finset V}

theorem removable_subset (h : Removable G R B) : B ⊆ R := by
  induction h with
  | nil => exact empty_subset _
  | snoc _ hv _ _ ih => exact insert_subset hv ih

theorem removable_union (hb : Removable G R B) (hc : Removable G R C) :
    Removable G R (B ∪ C) := by
  induction hc with
  | nil => simpa
  | @snoc U v prev hv fresh low ih =>
    rw [union_insert]
    by_cases mem : v ∈ B ∪ U
    · rw [insert_eq_of_mem mem]
      exact ih
    · apply Removable.snoc ih hv mem
      have sub : R \ (B ∪ U) ⊆ R \ U :=
        sdiff_subset_sdiff Subset.rfl subset_union_right
      exact (into_mono G v sub).trans low

theorem removable_biUnion (D : Finset V) (f : V → Finset V)
    (hf : ∀ v ∈ D, Removable G R (f v)) :
    Removable G R (D.biUnion f) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [biUnion_empty]
    exact Removable.nil
  | @insert v D hv ih =>
    rw [biUnion_insert]
    exact removable_union G (hf _ (mem_insert_self _ _))
      (ih fun u hu => hf _ (mem_insert_of_mem hu))

/-- Convert a finite certificate of removability into an order of
exactly the certified set. -/
theorem removable_chain (hb : Removable G R B) :
    ∃ P : ℕ → Finset V, PrefixChain R P B.card ∧ P B.card = B ∧
      ∀ i, i < B.card → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v (R \ P i) ≤ 3 := by
  induction hb with
  | nil =>
    refine ⟨fun _ => ∅, ⟨rfl, ?_⟩, rfl, ?_⟩ <;> simp
  | @snoc U v prev hv fresh low ih =>
    obtain ⟨P, hp, fin, step⟩ := ih
    let Q : ℕ → Finset V := fun i => if i ≤ U.card then P i else insert v U
    have q0 : Q 0 = ∅ := by simp [Q, hp.1]
    have qlast : Q (U.card+1) = insert v U := by simp [Q]
    have qs (i : ℕ) (hi : i < U.card+1) :
        ∃ u ∈ R, u ∉ Q i ∧ Q (i+1) = insert u (Q i) ∧ into G u (R \ Q i) ≤ 3 := by
      by_cases lt : i < U.card
      · have e : Q i = P i := if_pos (by omega)
        have f : Q (i+1) = P (i+1) := if_pos lt
        rw [e,f]
        exact step i lt
      · have eq : i = U.card := by omega
        subst i
        have f : Q U.card = U := by simp [Q,fin]
        rw [qlast,f]
        exact ⟨v,hv,fresh,rfl,low⟩
    rw [card_insert_of_notMem fresh]
    refine ⟨Q, ⟨q0, ?_⟩, qlast, qs⟩
    intro i hi
    obtain ⟨u, hr, fresh, eq, _⟩ := qs i hi
    exact ⟨u,hr,fresh,eq⟩

variable {P : ℕ → Finset V} {m : ℕ}

theorem removable_prefix (hp : PrefixChain R P m)
    (step : ∀ i, i < m → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
      into G v (R \ P i) ≤ 3)
    {i : ℕ} (hi : i ≤ m) : Removable G R (P i) := by
  induction i with
  | zero =>
    rw [hp.1]
    exact Removable.nil
  | succ i ih =>
    obtain ⟨v,hv,fresh,eq,low⟩ := step i hi
    rw [eq]
    exact Removable.snoc (ih (by omega)) hv fresh low

/-- An inserted vertex with no later neighbors can be left out of the
entire order. The extra remaining vertex changes no later removal degree. -/
theorem erase_terminal (hp : PrefixChain R P m)
    (step : ∀ i, i < m → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
      into G v (R \ P i) ≤ 3)
    {i : ℕ} (hi : i < m) {v : V} (hv : v ∈ P (i+1)) (fresh : v ∉ P i)
    (noLater : ∀ w ∈ P m, w ∉ P (i+1) → ¬ G.Adj v w) :
    Removable G R ((P m).erase v) := by
  have all (j : ℕ) (hl : i+1 ≤ j) (hr : j ≤ m) :
      Removable G R ((P j).erase v) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : j = i
      · subst j
        obtain ⟨x,_,_,e,_⟩ := step i hi
        rw [e] at hv ⊢
        have vx : v = x := (mem_insert.mp hv).resolve_right fresh
        subst x
        rw [erase_insert fresh]
        exact removable_prefix G hp step hi.le
      · obtain ⟨x,hx,hx',e,low⟩ := step j hr
        have vi : v ∈ P j := hp.mono (by omega : i+1 ≤ j) (by omega) hv
        have neq : x ≠ v := by
          intro h
          exact hx' (h.symm ▸ vi)
        have xm : x ∈ P m := hp.mono hr le_rfl (by rw [e]; exact mem_insert_self _ _)
        have tail : x ∉ P (i+1) :=
          fun h => hx' (hp.mono (by omega : i+1 ≤ j) (by omega) h)
        have edge := noLater x xm tail
        rw [e, erase_insert_of_ne neq]
        apply Removable.snoc (ih (by omega) (by omega)) hx
          (fun hm => hx' (mem_erase.mp hm).2)
        apply le_trans _ low
        unfold into
        apply card_le_card
        intro z hz
        obtain ⟨hz,adj⟩ := mem_filter.mp hz
        have zv : z ≠ v := fun h => edge (h ▸ adj.symm)
        obtain ⟨zR,out⟩ := mem_sdiff.mp hz
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨zR, fun zP => out (mem_erase.mpr ⟨zv,zP⟩)⟩,adj⟩
  exact all m hi le_rfl

theorem minimal_block_order (hb : Removable G R B) {t : V} (target : t ∈ B)
    (shortest : ∀ C : Finset V, Removable G R C → t ∈ C → B.card ≤ C.card) :
    ∃ P : ℕ → Finset V, PrefixChain R P B.card ∧
      (∀ i, i < B.card → ∃ v ∈ R, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v (R \ P i) ≤ 3) ∧
      ∀ i, i+1 < B.card → ∀ v ∈ P (i+1), v ∉ P i →
        ∃ w ∈ P B.card, w ∉ P (i+1) ∧ G.Adj v w := by
  obtain ⟨P,hp,fin,step⟩ := removable_chain G hb
  refine ⟨P,hp,step,?_⟩
  intro i hi v hv fresh
  by_contra! noLater
  have tn : t ≠ v := by
    intro eq
    subst t
    have small := shortest _ (removable_prefix G hp step hi.le) hv
    rw [hp.card hi.le] at small
    omega
  have rm := erase_terminal G hp step (by omega : i < B.card) hv fresh noLater
  rw [fin] at rm
  have mem : v ∈ B := by
    have := hp.mono hi.le le_rfl hv
    rwa [fin] at this
  have shorter := shortest _ rm (mem_erase.mpr ⟨tn,target⟩)
  have strict := card_lt_card (erase_ssubset mem)
  omega

end Removing

section Neighborhoods
variable [Fintype V]

/-- Radius-n closed neighborhood, calculated by iteration. -/
def blockBall (D : Finset V) : ℕ → Finset V
  | 0 => D
  | n+1 => blockBall D n ∪ (blockBall D n).biUnion (fun v => G.neighborFinset v)

theorem blockBall_mono (D : Finset V) {i j : ℕ} (h : i ≤ j) :
    blockBall G D i ⊆ blockBall G D j := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact Subset.rfl
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Subset.rfl
    · rw [blockBall.eq_2]
      exact (ih (by omega)).trans subset_union_left

theorem blockBall_size (reg : G.IsRegularOfDegree 7) (D : Finset V) (n : ℕ) :
    (blockBall G D n).card ≤ 8^n * D.card := by
  induction n with
  | zero => simp [blockBall]
  | succ n ih =>
    let F := blockBall G D n
    have sum : (F.biUnion (fun v => G.neighborFinset v)).card ≤ F.card * 7 := by
      apply le_trans card_biUnion_le
      have deg (u : V) : (G.neighborFinset u).card = 7 :=
        (SimpleGraph.card_neighborFinset_eq_degree G u).trans (reg u)
      simp [deg]
    have size := card_union_le F (F.biUnion (fun v => G.neighborFinset v))
    rw [blockBall, Nat.pow_succ, Nat.mul_right_comm]
    change (F ∪ F.biUnion (fun v => G.neighborFinset v)).card ≤ 8^n * D.card * 8
    change F.card ≤ 8^n * D.card at ih
    omega

/-- A removable set of size i is within distance i of an original
defect or a previously removed vertex. -/
theorem removable_near {A S B : Finset V} (hb : Removable G (A \ S) B) :
    B ⊆ blockBall G (S ∪ A.filter (fun x => into G x A ≤ 3)) B.card := by
  let D := S ∪ A.filter (fun x => into G x A ≤ 3)
  change B ⊆ blockBall G D B.card
  induction hb with
  | nil => exact empty_subset _
  | @snoc U v prev hv fresh low ih =>
    rw [card_insert_of_notMem fresh]
    have keep : blockBall G D U.card ⊆ blockBall G D (U.card + 1) :=
      blockBall_mono G D (by omega)
    have start : D ⊆ blockBall G D U.card := blockBall_mono G D (Nat.zero_le _)
    refine insert_subset ?_ (ih.trans keep)
    by_cases defect : into G v A ≤ 3
    · exact keep (start (mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, defect⟩)))
    have hit : ∃ u ∈ S ∪ U, G.Adj v u := by
      by_contra! missed
      apply defect
      apply le_trans _ low
      unfold into
      apply card_le_card
      intro z hz
      obtain ⟨az,edge⟩ := mem_filter.mp hz
      have zs : z ∉ S := fun h => missed z (mem_union_left _ h) edge
      have zu : z ∉ U := fun h => missed z (mem_union_right _ h) edge
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨az,zs⟩,zu⟩,edge⟩
    obtain ⟨u,hu,edge⟩ := hit
    have near : u ∈ blockBall G D U.card := by
      rcases mem_union.mp hu with hs | hU
      · exact start (mem_union_left _ hs)
      · exact ih hU
    rw [blockBall]
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨u,near, by rw [SimpleGraph.mem_neighborFinset]; exact edge.symm⟩)

/-- Hard vertices cannot be reached by removing fewer than k vertices,
counting the target itself. -/
def HardVertex (R : Finset V) (k : ℕ) (t : V) : Prop :=
  ∀ B : Finset V, Removable G R B → t ∈ B → k ≤ B.card

theorem hard_vertex_exists [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ T, Friendly G T) {A S : Finset V} (minA : MinimumLegal G A)
    (k : ℕ) (large : 8^(k+3)*(S.card+1) < Fintype.card V) :
    ∃ t ∈ A \ S, HardVertex G (A \ S) k t := by
  classical
  by_contra! easy
  let D := S ∪ A.filter (fun x => into G x A ≤ 3)
  have near : A ⊆ blockBall G D k := by
    intro t ht
    by_cases hs : t ∈ S
    · have base : D ⊆ blockBall G D k := blockBall_mono G D (Nat.zero_le _)
      exact base (mem_union_left _ hs)
    have h := easy t (mem_sdiff.mpr ⟨ht,hs⟩)
    unfold HardVertex at h
    push Not at h
    obtain ⟨B,hb,mem,small⟩ := h
    exact blockBall_mono G D small.le (removable_near G hb mem)
  have defBound := at_most_four_defects G reg exc minA
  have sb := card_union_le S (A.filter (fun x => into G x A ≤ 3))
  have dcard : D.card ≤ 4*(S.card+1) := by unfold D; omega
  have localBound := (card_le_card near).trans (blockBall_size G reg D k)
  have scaled := localBound.trans (Nat.mul_le_mul_left (8^k) dcard)
  have whole := shore_size G reg exc minA
  have scale : 8^k * (4*(S.card+1)) = 4 * (8^k * (S.card+1)) := by ring
  have scale' : 8^(k+3) * (S.card+1) = 512 * (8^k * (S.card+1)) := by
    rw [pow_add]; ring
  rw [scale] at scaled
  rw [scale'] at large
  omega

end Neighborhoods

section HardTarget
variable [Fintype V]

/-- One hard vertex has at most three neighbors among hard vertices.
Before removing it, we need only remove its easy neighbors. -/
theorem hard_target_cover (reg : G.IsRegularOfDegree 7)
    {R : Finset V} (noCore : Coreless G R) (k : ℕ) (hk : 0 < k)
    (hard : ∃ t ∈ R, HardVertex G R k t) :
    ∃ t ∈ R, HardVertex G R k t ∧
      ∃ B : Finset V, Removable G R B ∧ t ∈ B ∧ B.card ≤ 7*k := by
  classical
  let H := R.filter (HardVertex G R k)
  have hsub : H ⊆ R := filter_subset _ _
  have ne : H.Nonempty := by
    obtain ⟨t,ht,ht'⟩ := hard
    exact ⟨t,mem_filter.mpr ⟨ht,ht'⟩⟩
  have low : ∃ t ∈ H, into G t H ≤ 3 := by
    by_contra! high
    exact noCore H hsub ⟨ne,fun x hx => high x hx⟩
  obtain ⟨t,ht,lt⟩ := low
  obtain ⟨tR,tHard⟩ := mem_filter.mp ht
  let D := (R \ H).filter (G.Adj t)
  have easy (u : V) : ∃ B : Finset V, u ∈ D →
      Removable G R B ∧ u ∈ B ∧ B.card < k := by
    by_cases hu : u ∈ D
    · have parts := mem_sdiff.mp (mem_filter.mp hu).1
      have nothard : ¬ HardVertex G R k u :=
        fun h => parts.2 (mem_filter.mpr ⟨parts.1,h⟩)
      unfold HardVertex at nothard
      push Not at nothard
      obtain ⟨B,hb,mem,small⟩ := nothard
      exact ⟨B,fun _ => ⟨hb,mem,small⟩⟩
    · exact ⟨∅,fun h => (hu h).elim⟩
  choose f hf using easy
  let U := D.biUnion f
  have rU : Removable G R U := removable_biUnion G D f fun v hv => (hf v hv).1
  have fresh : t ∉ U := by
    intro h
    obtain ⟨u,hu,tmem⟩ := mem_biUnion.mp h
    exact (hf u hu).2.2.not_ge (tHard _ (hf u hu).1 tmem)
  have peel : into G t (R \ U) ≤ 3 := by
    apply le_trans _ lt
    unfold into
    apply card_le_card
    intro u hu
    obtain ⟨rem,edge⟩ := mem_filter.mp hu
    obtain ⟨ur,un⟩ := mem_sdiff.mp rem
    refine mem_filter.mpr ⟨?_,edge⟩
    by_contra outside
    have hd : u ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨ur,outside⟩,edge⟩
    exact un (mem_biUnion.mpr ⟨u,hd,(hf u hd).2.1⟩)
  have num : D.card ≤ 7 := by
    have sub : D ⊆ G.neighborFinset t := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset]
      exact (mem_filter.mp hu).2
    have bound := card_le_card sub
    rwa [SimpleGraph.card_neighborFinset_eq_degree, reg t] at bound
  have usize : U.card ≤ 7*(k-1) := by
    calc
      U.card ≤ ∑ u ∈ D, (f u).card := card_biUnion_le
      _ ≤ ∑ _u ∈ D, (k-1) := by
        apply sum_le_sum
        intro u hu
        have h := (hf u hu).2.2
        omega
      _ = D.card*(k-1) := by simp
      _ ≤ 7*(k-1) := Nat.mul_le_mul_right _ num
  refine ⟨t,tR,tHard,insert t U, Removable.snoc rU tR fresh peel, mem_insert_self _ _, ?_⟩
  rw [card_insert_of_notMem fresh]
  omega

/-- For any previous removals S, expose between k and 7k further
vertices in a genuine peeling sequence. Every new vertex except the
last has a later neighbor in this very block. -/
theorem peel_block (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ T, Friendly G T)
    {A S : Finset V} (minA : MinimumLegal G A) (_sub : S ⊆ A)
    (k : ℕ) (hk : 0 < k) (large : 8^(k+3)*(S.card+1) < Fintype.card V) :
    ∃ (m : ℕ) (P : ℕ → Finset V), k ≤ m ∧ m ≤ 7*k ∧
      PrefixChain (A \ S) P m ∧
      (∀ i, i < m → ∃ v ∈ A \ S, v ∉ P i ∧ P (i+1) = insert v (P i) ∧
        into G v ((A \ S) \ P i) ≤ 3) ∧
      ∀ i, i+1 < m → ∀ v ∈ P (i+1), v ∉ P i →
        ∃ w ∈ P m, w ∉ P (i+1) ∧ G.Adj v w := by
  classical
  let inst : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hard := hard_vertex_exists G reg exc minA k large
  have noCore := coreless_mono G minA.1 (sdiff_subset : A \ S ⊆ A)
  obtain ⟨t,_,ht,C,rC,mem,bound⟩ := hard_target_cover G reg noCore k hk hard
  let choices := (univ : Finset (Finset V)).filter
    (fun B => Removable G (A \ S) B ∧ t ∈ B)
  have has : C ∈ choices := mem_filter.mpr ⟨mem_univ _,rC,mem⟩
  obtain ⟨B,hb,best⟩ := choices.exists_min_image Finset.card ⟨C,has⟩
  obtain ⟨rB,tB⟩ := (mem_filter.mp hb).2
  have minimal (U : Finset V) (rU : Removable G (A \ S) U) (tu : t ∈ U) :
      B.card ≤ U.card := best U (mem_filter.mpr ⟨mem_univ _,rU,tu⟩)
  obtain ⟨P,chain,steps,linked⟩ := minimal_block_order G rB tB minimal
  exact ⟨B.card,P,ht _ rB tB,(best C has).trans bound,chain,steps,linked⟩
end HardTarget

end PrefixDensityGraph

namespace PrefixDensityGraph

/-- One order works for all sizes and error tolerances simultaneously. -/
theorem has_few_terminals : HasOrders FewTerminals := by
  intro V _ _ G _ reg exc A minA
  apply chunk_order G minA.1
  intro S sub k hk large
  exact peel_block G reg exc minA sub k hk large

end PrefixDensityGraph

/-!
# Counting components and flags in an interval of an admissible order

A closed piece is charged to its last vertex, which is terminal. A piece
with a single possible outside neighbor can instead charge a contact with
the earlier prefix or an original defect.
-/
namespace PrefixDensityGraph
open Finset

variable {V ι : Type} [DecidableEq V] {A : Finset V} {P : ℕ → Finset V} {n t x : ℕ}

/-- Locate the last vertex of a nonempty subset of a prefix. -/
theorem last_in_prefix (hp : PrefixChain A P n) {B : Finset V} (ne : B.Nonempty)
    (inc : B ⊆ P t) :
    ∃ i < t, B ⊆ P (i+1) ∧ ∃ v ∈ B, v ∉ P i := by
  let times := (range (t+1)).filter (fun j => B ⊆ P j)
  have mem : t ∈ times := mem_filter.mpr ⟨mem_range.mpr (by omega),inc⟩
  obtain ⟨j,hj,early⟩ := times.exists_min_image id ⟨t,mem⟩
  obtain ⟨r,h⟩ := mem_filter.mp hj
  have le := mem_range.mp r
  cases j with
  | zero =>
    rw [hp.1] at h
    obtain ⟨v,hv⟩ := ne
    exact (notMem_empty v (h hv)).elim
  | succ j =>
    refine ⟨j,by omega,h,not_subset.mp ?_⟩
    intro earlier
    have bad : j+1 ≤ j := early j (mem_filter.mpr ⟨mem_range.mpr (by omega),earlier⟩)
    omega

/-- Locate the first vertex of a nonempty subset of a prefix. -/
theorem first_in_prefix (hp : PrefixChain A P n) {B : Finset V} (ne : B.Nonempty)
    (inc : B ⊆ P t) :
    ∃ i < t, Disjoint B (P i) ∧ ∃ v ∈ B, v ∈ P (i+1) := by
  let times := (range (t+1)).filter (fun j => ¬Disjoint B (P j))
  obtain ⟨v,hv⟩ := ne
  have mem : t ∈ times := mem_filter.mpr
    ⟨mem_range.mpr (by omega),not_disjoint_iff.mpr ⟨v,hv,inc hv⟩⟩
  obtain ⟨j,hj,early⟩ := times.exists_min_image id ⟨t,mem⟩
  obtain ⟨r,h⟩ := mem_filter.mp hj
  have le := mem_range.mp r
  cases j with
  | zero => simp [hp.1] at h
  | succ j =>
    refine ⟨j,by omega,?_,not_disjoint_iff.mp h⟩
    by_contra earlier
    have bad : j+1 ≤ j := early j (mem_filter.mpr ⟨mem_range.mpr (by omega),earlier⟩)
    omega

omit [DecidableEq V] in
/-- A hitting set bounds the size of a family of disjoint pieces. -/
theorem disjoint_hitting (I : Finset ι) (B : ι → Finset V) (D : Finset V)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (hit : ∀ i ∈ I, ∃ v ∈ B i, v ∈ D) : I.card ≤ D.card := by
  classical
  by_cases ne : I.Nonempty
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨v,_⟩ := hit i hi
    let _ : Nonempty V := ⟨v⟩
    choose! f hf hd using hit
    apply card_le_card_of_injOn f
    · exact fun j hj => hd j hj
    · intro j hj k hk same
      by_contra diff
      have fj : f j ∈ B k := same.symm ▸ hf k hk
      exact disjoint_left.mp (pair j hj k hk diff) (hf j hj) fj
  · simp [not_nonempty_iff_eq_empty.mp ne]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def terminalVertices (P : ℕ → Finset V) (t : ℕ) : Finset V :=
  (terminalIndices G P t).biUnion (fun i => P (i+1) \ P i)

theorem terminal_card (hp : PrefixChain A P n) (ht : t ≤ n) :
    (terminalVertices G P t).card ≤ (terminalIndices G P t).card := by
  unfold terminalVertices
  calc
    _ ≤ ∑ i ∈ terminalIndices G P t, (P (i+1) \ P i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ terminalIndices G P t, 1 := by
      apply sum_le_sum
      intro i hi
      have lt : i < n := ((mem_terminals G).mp hi).1.trans_le ht
      rw [card_sdiff_of_subset (hp.mono (Nat.le_succ i) lt),
        hp.card (show i+1 ≤ n from lt),hp.card lt.le]
      omega
    _ = _ := by simp

theorem interval_terminal (hp : PrefixChain A P n) (ht : t ≤ n) (hx : x ≤ t)
    {B : Finset V} (ne : B.Nonempty) (inc : B ⊆ P t \ P x)
    (closed : ∀ v ∈ B, ∀ w ∈ P t \ P x, G.Adj v w → w ∈ B) :
    ∃ v ∈ B, v ∈ terminalVertices G P t := by
  obtain ⟨i,hi,cover,v,hv,out⟩ := last_in_prefix hp ne (inc.trans sdiff_subset)
  have xle : x ≤ i := by
    by_contra! bad
    have xt : x ≤ n := hx.trans ht
    exact (mem_sdiff.mp (inc hv)).2 (hp.mono bad xt (cover hv))
  have key : i ∈ terminalIndices G P t := by
    refine (mem_terminals G).mpr ⟨hi,v,cover hv,out,?_⟩
    intro w wt late adj
    have wx : w ∉ P x := fun a => late (hp.mono (by omega) (by omega) a)
    exact late (cover (closed v hv w (mem_sdiff.mpr ⟨wt,wx⟩) adj))
  exact ⟨v,hv,mem_biUnion.mpr ⟨i,key,mem_sdiff.mpr ⟨cover hv,out⟩⟩⟩

/-- Applies to disjoint connected components, or even to closed pieces
that are unions of components. -/
theorem interval_components (hp : PrefixChain A P n) (ht : t ≤ n) (hx : x ≤ t)
    (I : Finset ι) (B : ι → Finset V)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (ne : ∀ i ∈ I, (B i).Nonempty)
    (inc : ∀ i ∈ I, B i ⊆ P t \ P x)
    (closed : ∀ i ∈ I, ∀ v ∈ B i, ∀ w ∈ P t \ P x, G.Adj v w → w ∈ B i) :
    I.card ≤ (terminalIndices G P t).card := by
  refine le_trans (disjoint_hitting I B (terminalVertices G P t) pair ?_)
    (terminal_card G hp ht)
  exact fun i hi => interval_terminal G hp ht hx (ne i hi) (inc i hi) (closed i hi)

omit [DecidableEq V] in
/-- The number of vertices receiving an earlier contact is at most
the number of such contacts. -/
theorem touched_card (Y X : Finset V) :
    (Y.filter (fun v => 0 < into G v X)).card ≤ arcs G X Y := by
  rw [arcs_comm G X Y]
  have upper : (∑ v ∈ Y, if 0 < into G v X then (1:ℕ) else 0) ≤ arcs G Y X := by
    apply sum_le_sum
    intro v _
    split <;> omega
  simpa using upper

/-- Each nondefect had a neighbor among the preceding removals. -/
theorem has_earlier (rm : Removes G A P n)
    {i : ℕ} (hi : i < n) {v : V} (hv : v ∈ P (i+1)) (fresh : v ∉ P i)
    (nd : 4 ≤ into G v A) : ∃ w ∈ P i, G.Adj v w := by
  obtain ⟨z,_,_,step,low⟩ := rm i hi
  rw [step] at hv
  have eq := (mem_insert.mp hv).resolve_right fresh
  subst z
  by_contra no
  have inc : A.filter (G.Adj v) ⊆ (A \ P i).filter (G.Adj v) := by
    intro w hw
    obtain ⟨wa,adj⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨wa,fun h => no ⟨w,h,adj⟩⟩,adj⟩
  have bound : into G v A ≤ into G v (A \ P i) := card_le_card inc
  omega

/-- Every outside neighbor of the piece is the same vertex. An earlier
contact with that vertex precludes a later one at the other end of the order. -/
theorem interval_attachment (hp : PrefixChain A P n) (rm : Removes G A P n)
    (ht : t ≤ n) (hx : x ≤ t) {B : Finset V} (ne : B.Nonempty)
    (inc : B ⊆ P t \ P x)
    (one : ∀ a ∈ B, ∀ u ∈ P t \ P x, u ∉ B → G.Adj a u →
      ∀ b ∈ B, ∀ v ∈ P t \ P x, v ∉ B → G.Adj b v → u = v) :
    ∃ v ∈ B, v ∈ terminalVertices G P t ∪
      ((P t \ P x).filter (fun z => 0 < into G z (P x)) ∪
       A.filter (fun z => into G z A ≤ 3)) := by
  obtain ⟨i,hi,dis,a,ha,ain⟩ := first_in_prefix hp ne (inc.trans sdiff_subset)
  have ax := (mem_sdiff.mp (inc ha)).2
  have av : a ∈ A := hp.subset ht (mem_sdiff.mp (inc ha)).1
  by_cases bad : into G a A ≤ 3
  · exact ⟨a,ha,mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inr (mem_filter.mpr ⟨av,bad⟩))))⟩
  obtain ⟨u,hu,adj⟩ :=
    has_earlier G rm (hi.trans_le ht) ain (disjoint_left.mp dis ha) (by omega)
  by_cases ux : u ∈ P x
  · have pos : 0 < into G a (P x) := card_pos.mpr ⟨u,mem_filter.mpr ⟨ux,adj⟩⟩
    exact ⟨a,ha,mem_union.mpr (Or.inr
      (mem_union.mpr (Or.inl (mem_filter.mpr ⟨inc ha,pos⟩))))⟩
  have uY : u ∈ P t \ P x := mem_sdiff.mpr ⟨hp.mono hi.le ht hu,ux⟩
  have out : u ∉ B := fun ub => disjoint_left.mp dis ub hu
  obtain ⟨j,hj,cover,b,hb,fresh⟩ := last_in_prefix hp ne (inc.trans sdiff_subset)
  have ij : i ≤ j := by
    by_contra! earlier
    exact disjoint_left.mp dis hb (hp.mono earlier (hi.trans_le ht).le (cover hb))
  have xj : x ≤ j := by
    by_contra! earlier
    exact ax (hp.mono earlier (hx.trans ht) (cover ha))
  have key : j ∈ terminalIndices G P t := by
    refine (mem_terminals G).mpr ⟨hj,b,cover hb,fresh,?_⟩
    intro v vt late edge
    have vx : v ∉ P x := fun h => late (hp.mono (by omega) (by omega) h)
    have eq := one a ha u uY out adj b hb v (mem_sdiff.mpr ⟨vt,vx⟩)
      (fun vb => late (cover vb)) edge
    subst v
    exact late (hp.mono (by omega) (by omega) hu)
  have hit : b ∈ terminalVertices G P t :=
    mem_biUnion.mpr ⟨j,key,mem_sdiff.mpr ⟨cover hb,fresh⟩⟩
  exact ⟨b,hb,mem_union.mpr (Or.inl hit)⟩

variable [Fintype V]

/-- Choose one disjoint attached piece per flagged vertex. No tree property
beyond a unique possible outside neighbor is needed here. -/
theorem interval_flags [Nonempty V] (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) (minA : MinimumLegal G A)
    (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) (hx : x ≤ t)
    (F : Finset V) (B : V → Finset V)
    (pair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (B i) (B j))
    (ne : ∀ i ∈ F, (B i).Nonempty)
    (inc : ∀ i ∈ F, B i ⊆ P t \ P x)
    (outside : ∀ i ∈ F, ∀ v ∈ B i, ∀ w ∈ P t \ P x, w ∉ B i → G.Adj v w → w = i) :
    F.card ≤ arcs G (P x) (P t \ P x) + (terminalIndices G P t).card + 4 := by
  let T := terminalVertices G P t
  let D := A.filter fun v => into G v A ≤ 3
  let C := (P t \ P x).filter fun v => 0 < into G v (P x)
  have hit : F.card ≤ (T ∪ (C ∪ D)).card := by
    apply disjoint_hitting F B _ pair
    intro i hi
    apply interval_attachment G peel.1 good.1 ht hx (ne i hi) (inc i hi)
    intro a ha u hu ou au b hb v hv ov bv
    exact (outside i hi a ha u hu ou au).trans (outside i hi b hb v hv ov bv).symm
  have sb : T.card ≤ (terminalIndices G P t).card := terminal_card G peel.1 ht
  have db : D.card ≤ 4 := at_most_four_defects G reg exc minA
  have cb : C.card ≤ arcs G (P x) (P t \ P x) := touched_card G _ _
  have top := card_union_le T (C ∪ D)
  have mid := card_union_le C D
  omega

/-- A single numerical terminal budget covers both component counts and
the additive error in the flag bound, including the four defects. -/
theorem terminal_budget (hp : FewTerminals G A P)
    (h : ℕ) (hh : 0 < h) (ht : t ≤ A.card)
    (large : 1000*(2*h+1)^3 ≤ t)
    (space : 8^(2*(2*h)+3)*t < Fintype.card V) :
    h*((terminalIndices G P t).card + 4) ≤ t := by
  have term := hp.2 (2*h) (by omega) t ht large space
  rw [Nat.mul_assoc] at term
  have le : 8*h ≤ t := by
    nlinarith only [large,Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]
  rw [Nat.mul_add]
  omega

end PrefixDensityGraph

/-!
# Exact 2-core and resources on intervals of a peeling order

Deleting vertices of degree at most one can only increase twice the excess
on every subset. Conversely, every removed vertex except the terminals
pays for a distinct incident edge to a later vertex of the interval.
The number of attachments follows by counting earlier and later neighbors
together, without choosing components or a rooted spanning forest.
-/

namespace PrefixDensityGraph
open Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
def doubleExcess (S : Finset V) : ℤ :=
  (arcs G S S:ℤ) - 2*(S.card:ℤ)

def IsTwoCore (Y K : Finset V) : Prop :=
  K ⊆ Y ∧ (∀ v ∈ K, 2 ≤ into G v K) ∧
  (∀ S ⊆ Y, (∀ v ∈ S, 2 ≤ into G v S) → S ⊆ K) ∧
  ∀ S ⊆ Y, doubleExcess G S ≤ doubleExcess G (S ∩ K)

theorem leaf_strip (Y : Finset V) : ∃ K, IsTwoCore G Y K := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases closed : ∀ v ∈ Y, 2 ≤ into G v Y
    · refine ⟨Y,Subset.rfl,closed,fun _ h _ => h,?_⟩
      intro S sub
      rw [inter_eq_left.mpr sub]
    push Not at closed
    obtain ⟨v,hv,low⟩ := closed
    obtain ⟨K,sub,core,maximal,keep⟩ := ih (Y.erase v) (erase_ssubset hv)
    have vk : v ∉ K := fun h => notMem_erase _ _ (sub h)
    refine ⟨K,sub.trans (erase_subset _ _),core,?_,?_⟩
    · intro S inc deg
      apply maximal S _ deg
      intro w hw
      have ne : w ≠ v := by
        intro same
        subst w
        exact (not_le_of_gt low) ((deg _ hw).trans (into_mono G v inc))
      exact mem_erase.mpr ⟨ne,inc hw⟩
    · intro S inc
      have small : S.erase v ⊆ Y.erase v := erase_subset_erase _ inc
      have e : S.erase v ∩ K = S ∩ K := by
        rw [erase_inter]
        exact erase_eq_of_notMem (fun h => vk (mem_inter.mp h).2)
      have bound := keep _ small
      rw [e] at bound
      refine le_trans ?_ bound
      by_cases inside : v ∈ S
      · have le := (into_mono G v inc).trans_lt low
        have size := card_erase_of_mem inside
        have pos := card_pos.mpr (show S.Nonempty from ⟨v,inside⟩)
        have ar := erase_arcs G S inside
        unfold doubleExcess
        omega
      · rw [erase_eq_of_notMem inside]

theorem core_difference {Y K : Finset V} (core : IsTwoCore G Y K) :
    arcs G (Y \ K) (Y \ K) + 2*arcs G (Y \ K) K ≤ 2*(Y \ K).card := by
  have gain := core.2.2.2 Y Subset.rfl
  rw [inter_eq_right.mpr core.1] at gain
  let H := Y \ K
  have d : Disjoint H K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have e := union_arcs G H K d
  have c := card_union_of_disjoint d
  have hu : H ∪ K = Y := sdiff_union_of_subset core.1
  rw [hu] at e c
  unfold doubleExcess at gain
  change arcs G H H + 2*arcs G H K ≤ 2*H.card
  omega

variable {A : Finset V} {P : ℕ → Finset V} {n x t : ℕ}

/-- Remove the earliest vertex of H. Its outgoing edge, if any, disappears
permanently, since the other endpoint is later. -/
theorem later_budget (hp : PrefixChain A P n) (ht : t ≤ n)
    (K H : Finset V) (inc : H ⊆ P t)
    (cover : ∀ i < t, ∀ v ∈ H, v ∈ P (i+1) → v ∉ P i →
      ∀ w ∈ P t, w ∉ P (i+1) → w ∈ H ∪ K) :
    2*H.card ≤ arcs G H H + 2*arcs G H K + 2*(H ∩ terminalVertices G P t).card := by
  classical
  let D := terminalVertices G P t
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases ne : H.Nonempty
    · obtain ⟨i,hi,dis,v,hv,atI⟩ := first_in_prefix hp ne inc
      have before := disjoint_left.mp dis hv
      have nextCover : ∀ j < t, ∀ u ∈ H.erase v, u ∈ P (j+1) → u ∉ P j →
          ∀ w ∈ P t, w ∉ P (j+1) → w ∈ H.erase v ∪ K := by
        intro j hj u ur uj uf w wt wf
        have uh := (mem_erase.mp ur).2
        have le : i ≤ j := by
          by_contra! bad
          exact disjoint_left.mp dis uh (hp.mono bad (hi.le.trans ht) uj)
        have diff : w ≠ v := by
          intro same
          subst w
          exact wf (hp.mono (by omega) (by omega) atI)
        rcases mem_union.mp (cover j hj u uh uj uf w wt wf) with wh | wk
        · exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨diff,wh⟩))
        · exact mem_union.mpr (Or.inr wk)
      have rest := ih (H.erase v) (erase_ssubset hv) ((erase_subset _ _).trans inc) nextCover
      have size := card_erase_of_mem hv
      have pos := card_pos.mpr ne
      have internal := erase_arcs G H hv
      have cross : arcs G H K = into G v K + arcs G (H.erase v) K := by
        calc
          arcs G H K = arcs G (insert v (H.erase v)) K := by rw [insert_erase hv]
          _ = _ := sum_insert (notMem_erase _ _)
      change 2*H.card ≤ arcs G H H + 2*arcs G H K + 2*(H ∩ D).card
      change 2*(H.erase v).card ≤ arcs G (H.erase v) (H.erase v) +
        2*arcs G (H.erase v) K + 2*(H.erase v ∩ D).card at rest
      rw [erase_inter] at rest
      by_cases td : v ∈ D
      · have z : v ∈ H ∩ D := mem_inter.mpr ⟨hv,td⟩
        have eq := card_erase_of_mem z
        have someElem := card_pos.mpr (show (H ∩ D).Nonempty from ⟨v,z⟩)
        omega
      · have eq : (H ∩ D).erase v = H ∩ D :=
          erase_eq_of_notMem (fun h => td (mem_inter.mp h).2)
        rw [eq] at rest
        have out : 0 < into G v H + into G v K := by
          by_contra! zero
          apply td
          have key : i ∈ terminalIndices G P t := by
            refine (mem_terminals G).mpr ⟨hi,v,atI,before,?_⟩
            intro w wt wf adj
            rcases mem_union.mp (cover i hi v hv atI before w wt wf) with wh | wk
            · have h : 0 < into G v H := card_pos.mpr ⟨w,mem_filter.mpr ⟨wh,adj⟩⟩
              omega
            · have h : 0 < into G v K := card_pos.mpr ⟨w,mem_filter.mpr ⟨wk,adj⟩⟩
              omega
          exact mem_biUnion.mpr ⟨i,key,mem_sdiff.mpr ⟨atI,before⟩⟩
        omega
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem interval_excess_upper (hp : PrefixChain A P n) (ht : t ≤ n) (hx : x ≤ t)
    {K : Finset V} (inc : K ⊆ P t \ P x) :
    doubleExcess G K ≤ doubleExcess G (P t \ P x) + 2*((terminalIndices G P t).card:ℤ) := by
  let Y := P t \ P x
  let H := Y \ K
  have cover : ∀ i < t, ∀ v ∈ H, v ∈ P (i+1) → v ∉ P i →
      ∀ w ∈ P t, w ∉ P (i+1) → w ∈ H ∪ K := by
    intro i _ v vh vi _ w wt wf
    have vx := (mem_sdiff.mp (mem_sdiff.mp vh).1).2
    have xi : x ≤ i := by
      by_contra! bad
      exact vx (hp.mono bad (hx.trans ht) vi)
    have wx : w ∉ P x := fun z => wf (hp.mono (by omega) (by omega) z)
    have hu : H ∪ K = Y := sdiff_union_of_subset inc
    rw [hu]
    exact mem_sdiff.mpr ⟨wt,wx⟩
  have later := later_budget G hp ht K H (sdiff_subset.trans sdiff_subset) cover
  have d : Disjoint H K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have e := union_arcs G H K d
  have c := card_union_of_disjoint d
  have hu : H ∪ K = Y := sdiff_union_of_subset inc
  rw [hu] at e c
  have lim : (H ∩ terminalVertices G P t).card ≤ (terminalIndices G P t).card :=
    (card_le_card inter_subset_right).trans (terminal_card G hp ht)
  change doubleExcess G K ≤ doubleExcess G Y + _
  unfold doubleExcess
  omega

/-- At least two incidences per vertex in a prefix, except for missing
earlier neighbors at defects or missing later neighbors at terminals. -/
theorem two_in_prefix (hp : PrefixChain A P n) (rm : Removes G A P n) (ht : t ≤ n)
    {v : V} (hv : v ∈ P t) :
    2 ≤ into G v (P t) + (if v ∈ terminalVertices G P t then 1 else 0) +
      (if into G v A ≤ 3 then 1 else 0) := by
  obtain ⟨i,hi,dis,u,hu,atI⟩ :=
    first_in_prefix hp (singleton_nonempty v) (singleton_subset_iff.mpr hv)
  obtain rfl := mem_singleton.mp hu
  have fresh := disjoint_left.mp dis (mem_singleton_self _)
  have late (notT : u ∉ terminalVertices G P t) :
      ∃ w ∈ P t, w ∉ P (i+1) ∧ G.Adj u w := by
    by_contra no
    have key : i ∈ terminalIndices G P t := by
      exact (mem_terminals G).mpr ⟨hi,u,atI,fresh,fun w wt wf adj => no ⟨w,wt,wf,adj⟩⟩
    exact notT (mem_biUnion.mpr ⟨i,key,mem_sdiff.mpr ⟨atI,fresh⟩⟩)
  by_cases deficit : into G u A ≤ 3
  · by_cases terminal : u ∈ terminalVertices G P t
    · simp [deficit,terminal]
    · obtain ⟨w,wt,_,adj⟩ := late terminal
      have h : 0 < into G u (P t) := card_pos.mpr ⟨w,mem_filter.mpr ⟨wt,adj⟩⟩
      simp only [if_neg terminal,if_pos deficit]
      omega
  · obtain ⟨w,wi,adj⟩ := has_earlier G rm (hi.trans_le ht) atI fresh (by omega)
    have wt := hp.mono hi.le ht wi
    by_cases terminal : u ∈ terminalVertices G P t
    · have h : 0 < into G u (P t) := card_pos.mpr ⟨w,mem_filter.mpr ⟨wt,adj⟩⟩
      simp only [if_pos terminal,if_neg deficit]
      omega
    · obtain ⟨z,zt,zf,uz⟩ := late terminal
      have ne : w ≠ z := by
        intro e
        subst z
        exact zf (hp.mono (by omega) (by omega) wi)
      have sub : ({w,z} : Finset V) ⊆ (P t).filter (G.Adj u) :=
        insert_subset (mem_filter.mpr ⟨wt,adj⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨zt,uz⟩))
      have h : 2 ≤ into G u (P t) := by simpa [into,ne] using card_le_card sub
      omega

variable [Fintype V] [Nonempty V]

theorem prefix_incidence (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    (minA : MinimumLegal G A) (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) {H : Finset V} (inc : H ⊆ P t) :
    2*H.card ≤ arcs G H (P t) + (terminalIndices G P t).card + 4 := by
  have total : 2*H.card ≤ arcs G H (P t) +
      (H.filter (fun v => v ∈ terminalVertices G P t)).card +
      (H.filter (fun v => into G v A ≤ 3)).card := by
    calc
      _ = ∑ _v ∈ H, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ H, (into G v (P t) + (if v ∈ terminalVertices G P t then 1 else 0)
            + if into G v A ≤ 3 then 1 else 0) :=
        sum_le_sum (fun v hv => two_in_prefix G peel.1 good.1 ht (inc hv))
      _ = _ := by simp only [arcs,sum_add_distrib,sum_boole,Nat.cast_id]
  have a : (H.filter (fun v => v ∈ terminalVertices G P t)).card ≤
      (terminalIndices G P t).card :=
    (card_le_card (show H.filter (fun v => v ∈ terminalVertices G P t) ⊆
      terminalVertices G P t from fun _ h => (mem_filter.mp h).2)).trans
      (terminal_card G peel.1 ht)
  have b : (H.filter (fun v => into G v A ≤ 3)).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ (inc.trans (peel.1.subset ht)))).trans
      (at_most_four_defects G reg exc minA)
  omega

/-- Every actual 2-core attachment, counted with multiplicity, fits within
the initial contact budget plus the two explicit correction terms. -/
theorem core_contact_bound (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    (minA : MinimumLegal G A) (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) (hx : x ≤ t) {K : Finset V}
    (core : IsTwoCore G (P t \ P x) K) :
    arcs G K ((P t \ P x) \ K) ≤
      arcs G (P x) (P t \ P x) + (terminalIndices G P t).card + 4 := by
  let Y := P t \ P x
  let H := Y \ K
  have inc : H ⊆ Y := sdiff_subset
  have iy : Y ⊆ P t := sdiff_subset
  have total := prefix_incidence G reg exc minA peel good ht (inc.trans iy)
  have d : Disjoint H K := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have dx : Disjoint Y (P x) := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have first := left_union_arcs G H H K d
  have second := left_union_arcs G H Y (P x) dx
  have hu : H ∪ K = Y := sdiff_union_of_subset core.1
  have yu : Y ∪ P x = P t := sdiff_union_of_subset (peel.1.mono hx ht)
  rw [hu, arcs_comm G Y H, arcs_comm G K H] at first
  rw [yu, arcs_comm G (P t) H, arcs_comm G Y H] at second
  have bound := core_difference G core
  have early : arcs G (P x) H ≤ arcs G (P x) Y :=
    sum_le_sum (fun v _ => into_mono G v inc)
  change arcs G H H + 2*arcs G H K ≤ 2*H.card at bound
  change arcs G K H ≤ arcs G (P x) Y + (terminalIndices G P t).card + 4
  rw [arcs_comm G K H]
  omega

/-- The exact core exists, with both the excess allowance and the flag
allowance bounded by the same explicit terminal error. -/
theorem two_core_resources (reg : G.IsRegularOfDegree 7) (exc : ¬ ∃ S, Friendly G S)
    (minA : MinimumLegal G A) (peel : Peels G A P) (good : FewTerminals G A P)
    (ht : t ≤ A.card) (hx : x ≤ t) :
    let Y := P t \ P x
    let z := (terminalIndices G P t).card
    ∃ K, IsTwoCore G Y K ∧
      doubleExcess G K ≤ doubleExcess G Y + 2*(z:ℤ) ∧
      (K.filter (fun v => 0 < into G v (Y \ K))).card ≤ arcs G (P x) Y + z + 4 ∧
      arcs G K (Y \ K) ≤ arcs G (P x) Y + z + 4 := by
  obtain ⟨K,core⟩ := leaf_strip G (P t \ P x)
  have contacts := core_contact_bound G reg exc minA peel good ht hx core
  have flags := touched_card G K ((P t \ P x) \ K)
  rw [arcs_comm G _ K] at flags
  exact ⟨K,core,interval_excess_upper G peel.1 ht hx core.1,flags.trans contacts,contacts⟩

end PrefixDensityGraph

/-!
# The high-degree count from a basic subset order

The low-degree weight is summed by half-edges. The analytic input needed
here only concerns the subset obtained by removing the high vertices.
-/
namespace PrefixDensityGraph
open Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Sum over internal edges of I of 1−1/d(u)−1/d(v), where the degrees
refer to the ambient 2-core K. -/
def lowOmega (K I : Finset V) : ℚ :=
  ∑ v ∈ I, ((into G v I:ℚ)/2 - (into G v I:ℚ)/(into G v K:ℚ))

omit [DecidableEq V] in
theorem low_omega_bound {K I B : Finset V}
    (high : ∀ v ∈ K, 2 ≤ into G v K) (ik : I ⊆ K) (bi : B ⊆ I) :
    (doubleExcess G B:ℚ)/2 ≤ lowOmega G K I := by
  have identity : (doubleExcess G B:ℚ)/2 =
      ∑ v ∈ B, ((into G v B:ℚ)/2 - 1) := by
    unfold doubleExcess arcs
    simp only [sum_sub_distrib,div_eq_mul_inv,← sum_mul]
    simp
    ring
  rw [identity]
  unfold lowOmega
  calc
    _ ≤ ∑ v ∈ B, ((into G v I:ℚ)/2 - (into G v I:ℚ)/(into G v K:ℚ)) := by
      apply sum_le_sum
      intro v hv
      have d : 2 ≤ (into G v K:ℚ) := by exact_mod_cast high v (ik (bi hv))
      have h : (into G v I:ℚ) ≤ (into G v K:ℚ) := by exact_mod_cast into_mono G v ik
      have h' : (into G v B:ℚ) ≤ (into G v I:ℚ) := by exact_mod_cast into_mono G v bi
      have one := (div_le_one (by linarith only [d] : 0 < (into G v K:ℚ))).mpr h
      linarith only [one,h']
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg bi
      intro v hv _
      have d : 2 ≤ (into G v K:ℚ) := by exact_mod_cast high v (ik hv)
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) d)

theorem subset_excess_weight {Y H K S : Finset V} (core : IsTwoCore G Y K)
    (sub : S ⊆ Y \ H) :
    (doubleExcess G S:ℚ)/2 ≤ lowOmega G K (K \ H) := by
  have keep := core.2.2.2 S (sub.trans sdiff_subset)
  have inc : S ∩ K ⊆ K \ H := by
    intro v hv
    obtain ⟨vs,vk⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨vk,(mem_sdiff.mp (sub vs)).2⟩
  have le : (doubleExcess G S:ℚ) ≤ (doubleExcess G (S ∩ K):ℚ) := by exact_mod_cast keep
  exact le_trans (div_le_div_of_nonneg_right le (by norm_num : (0:ℚ) ≤ 2))
    (low_omega_bound G core.2.1 sdiff_subset inc)

variable {A : Finset V} {P Q : ℕ → Finset V} {n x t : ℕ}

theorem removal_cost_interval (hp : PrefixChain A P n) (rm : Removes G A P n)
    (hx : x ≤ t) (ht : t ≤ n) :
    isolatedCost G A (P t) + (t:ℤ) ≤ isolatedCost G A (P x) + (x:ℤ) := by
  induction t with
  | zero =>
    obtain rfl : x = 0 := by omega
    exact le_rfl
  | succ i ih =>
    by_cases e : x = i+1
    · subst x; exact le_rfl
    have prev := ih (by omega) (by omega)
    obtain ⟨v,_,fresh,step,low⟩ := rm i ht
    rw [step,peeling_step_cost G (hp.subset (by omega)) fresh]
    omega

theorem isolated_split (A I J : Finset V) (dis : Disjoint I J) :
    isolatedCost G A (I ∪ J) = isolatedCost G A I + isolatedCost G A J -
      2*(arcs G I J:ℤ) := by
  unfold isolatedCost
  rw [left_union_arcs G A I J dis,card_union_of_disjoint dis,union_arcs G I J dis]
  omega

/-- The incoming-boundary budget follows directly from isolated costs. -/
theorem shifted_subset_cost (hp : PrefixChain A P n) (rm : Removes G A P n)
    (hx : x ≤ t) (ht : t ≤ n) {H : Finset V} (inc : H ⊆ P t \ P x) :
    let Y := P t \ P x
    isolatedCost G A (Y \ H) ≤ -(Y.card:ℤ)+7*(H.card:ℤ)-(arcs G H H:ℤ)+
      2*(arcs G (P x) Y:ℤ) := by
  let Y := P t \ P x
  let L := Y \ H
  have dy : Disjoint (P x) Y := disjoint_left.mpr (fun _ h hy => (mem_sdiff.mp hy).2 h)
  have dl : Disjoint H L := disjoint_left.mpr (fun _ h hl => (mem_sdiff.mp hl).2 h)
  have xy : P x ∪ Y = P t := by rw [union_comm]; exact sdiff_union_of_subset (hp.mono hx ht)
  have hl : H ∪ L = Y := by rw [union_comm]; exact sdiff_union_of_subset inc
  have c := card_union_of_disjoint dy
  have ys := isolated_split G A _ _ dy
  have ls := isolated_split G A _ _ dl
  have degree := left_union_arcs G H H L dl
  rw [xy] at c ys
  rw [hl] at ls degree
  rw [arcs_comm G Y H,arcs_comm G L H] at degree
  have decl := removal_cost_interval G hp rm hx ht
  have cx := hp.card (hx.trans ht)
  have ct := hp.card ht
  have ya : Y ⊆ A := sdiff_subset.trans (hp.subset ht)
  have degreeA : arcs G H Y ≤ arcs G H A :=
    sum_le_sum (fun v _ => into_mono G v ya)
  have iso : isolatedCost G A H = 2*(arcs G H A:ℤ)-7*(H.card:ℤ)-(arcs G H H:ℤ) := rfl
  change isolatedCost G A L ≤ -(Y.card:ℤ)+7*(H.card:ℤ)-(arcs G H H:ℤ)+
    2*(arcs G (P x) Y:ℤ)
  omega

theorem first_integer_above (z : ℚ) (hz : 0 ≤ z) (cap : z < t) :
    ∃ j ≤ t, z < j ∧ (j:ℚ) ≤ z+1 := by
  let J := (range (t+1)).filter fun i : ℕ => z < (i:ℚ)
  have has : t ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega),cap⟩
  obtain ⟨j,hj,first⟩ := J.exists_min_image id ⟨t,has⟩
  obtain ⟨lim,lo⟩ := mem_filter.mp hj
  have jt := mem_range.mp lim
  refine ⟨j,by omega,lo,?_⟩
  cases j with
  | zero => simp at lo; linarith only [lo,hz]
  | succ i =>
    have last : (i:ℚ) ≤ z := by
      by_contra! bad
      have : i+1 ≤ i := first i (mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩)
      omega
    rw [Nat.cast_succ]
    exact add_le_add_left last _

variable [Fintype V]

theorem subset_excess_range (reg : G.IsRegularOfDegree 7) {L S : Finset V}
    (core : IsTwoCore G L S) (bound : L.card ≤ t) :
    0 ≤ (doubleExcess G S:ℚ)/2 ∧ (doubleExcess G S:ℚ)/2 ≤ 5*(t:ℚ)/2 := by
  have num := (card_le_card core.1).trans bound
  have lower : 2*S.card ≤ arcs G S S := by
    calc
      _ = ∑ _v ∈ S, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun v hv => core.2.1 v hv)
  have upper := split_arcs G S S reg
  have range : 0 ≤ doubleExcess G S ∧ doubleExcess G S ≤ 5*(t:ℤ) := by
    unfold doubleExcess
    omega
  have r : (0:ℚ) ≤ (doubleExcess G S:ℚ) ∧ (doubleExcess G S:ℚ) ≤ 5*(t:ℚ) := by
    exact_mod_cast range
  constructor <;> linarith only [r.1,r.2]

/-- Basic ordering input specialized to one subset and negative total
charge. The opposite prefix length has not been chosen yet. -/
def SubsetOrders (A L S : Finset V) (Q : ℕ → Finset V) (t : ℕ) (δ : ℚ) : Prop :=
  ∀ j ≤ t, isolatedCost G A L + 2*(arcs G L (Q j):ℤ) < 0 →
    ∃ U : ℕ → Finset V, PrefixChain L U L.card ∧
      ∀ i ≤ L.card, (isolatedCost G A (U i):ℚ) + 2*(arcs G (U i) (Q j):ℚ) ≤
        (1773/5000)*((doubleExcess G S:ℚ)/2) + δ

theorem charge_from_subset_order (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ D, Friendly G D) (minA : MinimumLegal G A)
    (hq : Peels G Aᶜ Q) (tq : t ≤ Aᶜ.card)
    {L S : Finset V} (la : L ⊆ A) (bound : L.card ≤ t) (core : IsTwoCore G L S)
    (δ ε m : ℚ) (slack : 0 ≤ δ) (scale : 10*δ < (t:ℚ)) (hm : 132/125 ≤ m)
    (old : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (orders : SubsetOrders G A L S Q t δ) :
    -(isolatedCost G A L:ℚ)/2 ≤
      (69/100)*((doubleExcess G S:ℚ)/2) + (243/125)*(δ+1)+ε := by
  obtain ⟨elo,ehi⟩ := subset_excess_range G reg core bound
  let z := (1773/5000)*((doubleExcess G S:ℚ)/2) + δ
  have hz : 0 ≤ z := by unfold z; linarith only [elo,slack]
  have cap : z < t := by unfold z; linarith only [ehi,slack,scale]
  obtain ⟨j,hj,lo,hi⟩ := first_integer_above z hz cap
  have jq := hj.trans tq
  have nonneg : 0 ≤ isolatedCost G A L + 2*(arcs G L (Q j):ℤ) := by
    by_contra! neg
    obtain ⟨U,hu,small⟩ := orders j hj neg
    have final : isolatedCost G A (U L.card) + 2*(arcs G (U L.card) (Q j):ℤ) < 0 := by
      rw [hu.final_set]
      exact neg
    obtain ⟨i,hi',bad⟩ := required_peak G reg exc minA (hu.ambient la)
      (hq.1.truncate jq) (fun l hl => hq.2 l (hl.trans jq)) final
    have bad' : (j:ℚ) ≤ (isolatedCost G A (U i):ℚ) + 2*(arcs G (U i) (Q j):ℚ) := by
      exact_mod_cast bad
    exact lo.not_ge (bad'.trans (small i hi'))
  have capacity := contact_capacity G reg (Q := Q j) la
  rw [hq.1.card jq] at capacity
  have det : -(isolatedCost G A L) ≤ 2*(3*(j:ℤ)-degreeWeight G Aᶜ (Q j)) := by omega
  have det' : -(isolatedCost G A L:ℚ) ≤ 2*(3*(j:ℚ)-(degreeWeight G Aᶜ (Q j):ℚ)) := by
    exact_mod_cast det
  have mj := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg j)
  unfold z at hi
  linarith only [elo,det',old j hj,mj,hi]

/-- For any H contained in the interval's 2-core K, in particular the
vertices of K with degree at least six, the third weighted count follows
from the basic subset reordering principle, with explicit finite error. -/
theorem interval_high_bound (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ D, Friendly G D) (minA : MinimumLegal G A)
    (hp : Peels G A P) (hq : Peels G Aᶜ Q) (good : FewTerminals G A P)
    (hx : x ≤ t) (ta : t ≤ A.card) (tb : t ≤ Aᶜ.card)
    {K H : Finset V} (core : IsTwoCore G (P t \ P x) K) (hk : H ⊆ K)
    (δ ε m : ℚ) (slack : 0 ≤ δ) (scale : 10*δ < (t:ℚ)) (hm : 132/125 ≤ m)
    (old : ∀ j, j ≤ t → m*j-ε ≤ (degreeWeight G Aᶜ (Q j):ℚ))
    (orders : ∀ S, IsTwoCore G ((P t \ P x) \ H) S →
      SubsetOrders G A ((P t \ P x) \ H) S Q t δ) :
    let Y := P t \ P x
    (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) ≤
      (arcs G (P x) Y:ℚ) - (Y.card:ℚ)/2 + (243/125)*(δ+1)+ε := by
  let Y := P t \ P x
  let L := Y \ H
  obtain ⟨S,coreS⟩ := leaf_strip G L
  have sub : L ⊆ P t := sdiff_subset.trans sdiff_subset
  have bound := (card_le_card sub).trans (hp.1.card ta).le
  have charge := charge_from_subset_order G reg exc minA hq tb
    (sub.trans (hp.1.subset ta)) bound coreS δ ε m slack scale hm old (orders S coreS)
  have excess := subset_excess_weight G core (H := H) coreS.1
  have raw := shifted_subset_cost G hp.1 good.1 hx ta (hk.trans core.1)
  have raw' : (isolatedCost G A L:ℚ) ≤ -(Y.card:ℚ)+7*(H.card:ℚ)-
      (arcs G H H:ℚ)+2*(arcs G (P x) Y:ℚ) := by exact_mod_cast raw
  change (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) ≤
      (arcs G (P x) Y:ℚ) - (Y.card:ℚ)/2 + (243/125)*(δ+1)+ε
  linarith only [raw',charge,excess]

end PrefixDensityGraph

/-!
# Finite movement into the certificate domains
An integer crossing may land slightly beyond either endpoint. The
clamped point and normalized remainder below involve only a bounded
loss, uniform in graph order and crossing rank.
-/

namespace PrefixDensityGraph

open Finset PrefixDensityRows

def clampLoss (B : ℕ) : ℚ := 1000*((B:ℚ)+1)

theorem clamp_interval (a b x t L : ℚ) (hab : a ≤ b) (ht : 0 < t)
    (hL : 0 ≤ L) (ha : a*t ≤ x+L) (hb : x ≤ b*t+L) :
    ∃ X : ℚ, a ≤ X ∧ X ≤ b ∧ |X*t-x| ≤ L := by
  by_cases h : x ≤ a*t
  · exact ⟨a,le_rfl,hab,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  by_cases k : b*t ≤ x
  · exact ⟨b,hab,le_rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  refine ⟨x/t,(le_div_iff₀ ht).2 (le_of_not_ge h),
    (div_le_iff₀ ht).2 (le_of_not_ge k),?_⟩
  rw [div_mul_cancel₀ _ ht.ne',sub_self,abs_zero]
  exact hL

theorem crossing_rank (r : Row) (hd : Domain r) (x t B : ℚ) (ht : 0 < t)
    (hB : 0 ≤ B)
    (low : (1-r.rho*r.target)*t ≤ (r.d*r.d+r.d-1-2*r.rho)*x+
        r.d*(2*B)+(r.d-1-2*r.rho+r.d))
    (high : (r.d-2*r.rho)*x ≤ (1-r.rho*r.target)*t+2*B+
        (r.d-1-2*r.rho+r.d)) :
    ∃ X : ℚ, r.lo ≤ X ∧ X ≤ r.hi ∧ |X*t-x| ≤ 10*(B+1) := by
  obtain ⟨_,_,hr,_,hD,_,_,hl,_⟩ := hd
  have hm : 0 ≤ r.old := by unfold Row.old; positivity
  have hd1 : 1 ≤ r.d := by linarith only [hD,hr]
  have hd5 : r.d ≤ 5 := by unfold Row.d; linarith only [hm]
  have dd := one_le_mul_of_one_le_of_one_le hd1 hd1
  have hp : 1 ≤ r.d*r.d+r.d-1-2*r.rho := by linarith only [dd,hD]
  have hq : 1 ≤ r.d-2*r.rho := by linarith only [hD]
  have hL : 0 ≤ 10*(B+1) := by positivity
  apply clamp_interval r.lo r.hi x t (10*(B+1)) hl.le ht hL
  · unfold Row.lo
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith only [hp] : 0 < r.d*r.d+r.d-1-2*r.rho)).2
    have he := mul_le_mul_of_nonneg_right hp hL
    have hu := mul_le_mul_of_nonneg_right hd5 hB
    linarith only [low,he,hu,hd5,hr]
  · unfold Row.hi
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add]
    apply (le_div_iff₀ (by linarith only [hq] : 0 < r.d-2*r.rho)).2
    have he := mul_le_mul_of_nonneg_right hq hL
    linarith only [high,he,hB,hr,hd5]

theorem crossing_J (r : Row) (hd : Domain r) (X x y t L : ℚ)
    (hL : 0 ≤ L) (hx : x-X*t ≤ L)
    (cross : 0 ≤ -t+(r.d-1)*x+r.d*y+r.rho*(r.target*t-2*x)) :
    r.J X*t ≤ y+L := by
  obtain ⟨_,_,hr,_,hD,_⟩ := hd
  have hd0 : 0 < r.d := by linarith only [hr,hD]
  have h := mul_le_mul_of_nonneg_left hx hD.le
  have g := mul_le_mul_of_nonneg_right
    (show r.d-1-2*r.rho ≤ r.d by linarith only [hr]) hL
  unfold Row.J Row.E
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd0).2
  linarith only [cross,h,g]

/-- Project the crossing data into the closed domain of the arithmetic
certificate, allowing errors of at most 1000 times the old budget plus
1000. The third estimate concerns raw edge excess in the shifted interval. -/
theorem crossing_clamp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    {P Q : ℕ → Finset V} {r : Row} {B t x y : ℕ} (hd : Domain r) (ht : 0 < t)
    (cross : CrossingData G A P Q r B t x y) :
    let Y := P t \ P x
    let R := (2-r.old)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
    ∃ X z : ℚ, r.lo ≤ X ∧ X ≤ r.hi ∧ 0 ≤ z ∧ z ≤ 2 ∧
      r.J X*t ≤ y+clampLoss B ∧
      (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤
        -(r.rho*r.E X+2*z)*t+clampLoss B ∧
      (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ (r.E X+z)*t+clampLoss B ∧
      (arcs G (P x) Y:ℚ) ≤ r.B X*t+clampLoss B ∧
      |X*t-x| ≤ clampLoss B ∧ |R-z*t| ≤ clampLoss B := by
  let Y := P t \ P x
  let R := (2-r.old)*x-(arcs G (P x) Y:ℚ)+(prefixDeficit G A (P t):ℚ)
  obtain ⟨_,_,_,_,_,lo,_,xl,xh,cost,ex,contacts,rl,rh,_⟩ := cross
  have B0 : 0 ≤ (B:ℚ) := Nat.cast_nonneg _
  have t0 : 0 < (t:ℚ) := by exact_mod_cast ht
  obtain ⟨X,hX,kX,hXx⟩ := crossing_rank r hd x t B t0 B0 xl xh
  have hRlo : -(B:ℚ) ≤ R := rl
  have hRhi : R ≤ 2*(t:ℚ)+(B:ℚ)/2 := rh
  obtain ⟨z,hz,kz,hzR⟩ := clamp_interval 0 2 R t B (by norm_num) t0 B0
    (by linarith only [hRlo]) (by linarith only [hRhi,B0])
  have hcost : (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤
      -r.rho*(r.target*t-2*(x:ℚ))-2*R+(r.d-1-2*r.rho+r.d)+2*B := cost
  have hex : (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤
      r.target*t-2*(x:ℚ)+R+B := ex
  have hc : (arcs G (P x) Y:ℚ) ≤ (2-r.old)*x+B := contacts
  have hm : 0 ≤ r.old := by unfold Row.old; positivity
  have m2 : r.old < 2 := lt_trans hd.1 hd.2.1
  have hr : 0 < r.rho := hd.2.2.1
  have hu : r.rho ≤ 4/5 := hd.2.2.2.1
  have hD : r.d ≤ 5 := by unfold Row.d; linarith only [hm]
  have hL : 0 ≤ 10*((B:ℚ)+1) := by positivity
  have hLL : 10*((B:ℚ)+1) ≤ clampLoss B := by
    unfold clampLoss
    linarith only [B0]
  have hx : (x:ℚ)-X*t ≤ 10*((B:ℚ)+1) := by
    linarith only [(abs_le.mp hXx).1]
  have hy := crossing_J r hd X x y t _ hL hx lo
  have hg := mul_le_mul_of_nonneg_left hx hr.le
  have hs := mul_le_mul_of_nonneg_right hu hL
  have hb := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr m2.le)
  have hv := mul_nonneg hm hL
  change ∃ X z : ℚ, r.lo ≤ X ∧ X ≤ r.hi ∧ 0 ≤ z ∧ z ≤ 2 ∧
      r.J X*t ≤ y+clampLoss B ∧
      (isolatedCost G A Y:ℚ)+2*(arcs G Y (Q y):ℚ) ≤
        -(r.rho*r.E X+2*z)*t+clampLoss B ∧
      (arcs G Y Y:ℚ)/2-(Y.card:ℚ) ≤ (r.E X+z)*t+clampLoss B ∧
      (arcs G (P x) Y:ℚ) ≤ r.B X*t+clampLoss B ∧
      |X*t-x| ≤ clampLoss B ∧ |R-z*t| ≤ clampLoss B
  refine ⟨X,z,hX,kX,hz,kz,hy.trans (add_le_add_right hLL _),
    ?_,?_,?_,hXx.trans hLL,?_⟩
  · unfold Row.E clampLoss
    linarith only [hcost,hg,hs,(abs_le.mp hzR).2,B0,hr,hD]
  · unfold Row.E clampLoss
    linarith only [hex,(abs_le.mp hXx).2,(abs_le.mp hzR).1,B0]
  · unfold Row.B clampLoss
    linarith only [hc,hb,hv,B0]
  · rw [abs_sub_comm]
    exact hzR.trans (by unfold clampLoss; linarith only [B0])

end PrefixDensityGraph

namespace PrefixDensityGraph
open Finset PrefixDensityRows
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def cost (A W S : Finset V) : ℚ :=
  (isolatedCost G A S : ℚ) + 2*(arcs G S W : ℚ)

def rawExcess (Y : Finset V) : ℚ := (arcs G Y Y : ℚ)/2 - Y.card

omit [Fintype V] [DecidableEq V] in
theorem int_cost_lt {A W S : Finset V} {y : ℕ}
    (h : cost G A W S < y) :
    isolatedCost G A S + 2*(arcs G S W:ℤ) < (y:ℤ) := by
  unfold cost at h
  exact_mod_cast h

theorem loss_scale (B t : ℕ) (large : 1000000000*(B+1) ≤ t) :
    0 < t ∧ 0 ≤ clampLoss B ∧ 1000000*clampLoss B ≤ (t:ℚ) := by
  have lifted : 1000000000*((B:ℚ)+1) ≤ t := by exact_mod_cast large
  unfold clampLoss
  exact ⟨by omega, by positivity, by linarith⟩

variable {A : Finset V} {P Q : ℕ → Finset V} {t x y : ℕ}

/-- Every defect touches the opposite first vertex, and a crossing
with positive t has moved at least one vertex from each side. -/
theorem positive_charges (reg : G.IsRegularOfDegree 7)
    (exc : ¬ ∃ S, Friendly G S) (mn : MinimumLegal G A)
    (p : Peels G A P) (q : Peels G Aᶜ Q) (gq : FewTerminals G Aᶜ Q)
    {r : Row} {B : ℕ} (hd : Domain r) (cross : CrossingData G A P Q r B t x y)
    (ta : t ≤ A.card) (tb : t ≤ Aᶜ.card) :
    ∀ v ∈ P t \ P x, 4 ≤ into G v A + into G v (Q y) := by
  obtain ⟨xt,yt,half,cl,cr,rest⟩ := cross
  have xa := xt.trans ta
  have yb := yt.trans tb
  have lens := legal_prefix_lengths G reg (p.1.subset xa) (q.1.subset yb)
    mn cl cr (by rw [p.1.card xa]; exact p.2 x xa)
    (by rw [q.1.card yb]; exact q.2 y yb)
  rw [p.1.card xa,q.1.card yb] at lens
  have yp : 1 ≤ y := by
    by_contra nz
    have x0 : x = 0 := by omega
    have y0 : y = 0 := by omega
    subst x; subst y
    have pos := mul_pos hd.2.2.2.2.2.1 (show 0 < (t:ℚ) by exact_mod_cast (show 0 < t by omega))
    have lo := rest.1
    simp only [Nat.cast_zero] at lo
    linarith only [lo,pos]
  obtain ⟨w,wa,_,ins,low⟩ := gq.1 0 (by omega)
  rw [q.1.1,sdiff_empty] at low
  have wy : w ∈ Q y := q.1.mono yp yb (by rw [ins]; exact mem_insert_self _ _)
  intro v hv
  by_cases hi : 4 ≤ into G v A
  · omega
  have opp := opposite_defects G reg exc mn (p.1.subset ta (mem_sdiff.mp hv).1)
    wa (by omega) low
  have h : 0 < into G v (Q y) := card_pos.mpr ⟨w,mem_filter.mpr ⟨wy,opp.1⟩⟩
  omega

omit [DecidableEq V] [Fintype V] in
theorem core_to_raw {K Y : Finset V} {u : ℕ}
    (h : doubleExcess G K ≤ doubleExcess G Y + 2*(u:ℤ))
    (small : 10000000*(u+4) ≤ t) :
    (doubleExcess G K:ℚ)/2 ≤ rawExcess G Y + (t:ℚ)/10000000 := by
  have cast : (doubleExcess G K:ℚ) ≤ (doubleExcess G Y:ℚ)+2*u := by exact_mod_cast h
  have hs : 10000000*((u:ℚ)+4) ≤ t := by exact_mod_cast small
  have val : (doubleExcess G Y:ℚ) = 2*rawExcess G Y := by
    unfold doubleExcess rawExcess
    push_cast
    ring
  linarith only [val,cast,hs]

/-- We keep the terminal precision as a parameter so the proof never
normalizes a huge power of eight. -/
theorem enough_space (T B h : ℕ) :
    ∃ L : ℕ, ∀ a n : ℕ, L ≤ a → a*L ≤ n →
      T ≤ a ∧ 10000000*(B+4) ≤ a ∧ 1000*(2*h+1)^3 ≤ a ∧
      8^(2*(2*h)+3)*a < n := by
  let q := 8^(2*(2*h)+3)
  let L := T+10000000*(B+4)+1000*(2*h+1)^3+q+1
  refine ⟨L,?_⟩
  intro a n hL hn
  have aux (a q c : ℕ) (ha : T+10000000*(B+4)+c+q+1 ≤ a) :
      0 < a ∧ T ≤ a ∧ 10000000*(B+4) ≤ a ∧ c ≤ a := by omega
  obtain ⟨pos,h1,h2,h3⟩ := aux a q (1000*(2*h+1)^3) hL
  have sm : q < L := Nat.lt_succ_of_le (Nat.le_add_left _ _)
  have less := Nat.mul_lt_mul_of_pos_left sm pos
  rw [Nat.mul_comm a q] at less
  exact ⟨h1,h2,h3,lt_of_lt_of_le less hn⟩

end PrefixDensityGraph

open Finset PrefixDensityGraph PrefixDensityRows

theorem stepDomain {r : Row} (g : GainRow r.old r.target r.rho)
    (old : r.old < r.target) (cap : r.target < 2) (rho : r.rho ≤ 4/5) : Domain r := by
  change 0 ≤ r.old ∧ 1/100 ≤ r.rho ∧ 0 < 1-r.rho*r.target ∧
    1-r.rho*r.target ≤ r.d-1-2*r.rho ∧
    1/40 ≤ (r.d-2*r.rho)-2*(1-r.rho*r.target) ∧ _ at g
  obtain ⟨_,rr,hk,kd,kw,_⟩ := g
  have rd : 0 < r.d := by linarith
  have den : 0 < r.d-2*r.rho := by linarith
  have dd := mul_pos rd rd
  have rd1 : 1 < r.d := by linarith
  have diff : r.d-2*r.rho < r.d*r.d+r.d-1-2*r.rho := by nlinarith only [rd1]
  refine ⟨old,cap,by linarith,rho,by linarith,hk,?_,?_,?_⟩
  · exact div_pos hk (den.trans diff)
  · exact div_lt_div_of_pos_left hk den diff
  · exact (div_lt_iff₀ den).2 (by linarith)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem Assembled.graphPart : OMA.R_opg_friendly_partitions_R2_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨fun n => GoodDensity FewTerminals ((n:ℚ)/10000), ?_, ?_, ?_⟩
  · simpa using good_initial FewTerminals
  · intro a b c prev _ _ _ _ _ _ hm hM hr hR hk kd kw ke law
    let r : Row := ⟨a,b,c⟩
    have gr : GainRow r.old r.target r.rho :=
      ⟨by unfold Row.old; positivity,hr,hk,kd,kw,ke⟩
    have hd := stepDomain gr hm hM hR
    refine advance_density has_few_terminals r gr hd ?_ prev
    obtain ⟨T, localOrder⟩ := law
    intro B
    obtain ⟨h,he⟩ : ∃ h : ℕ, 10000000 ≤ h := ⟨_,le_rfl⟩
    obtain ⟨L,lim⟩ := enough_space T B h
    refine ⟨L+1000000000*(B+1),?_⟩
    intro V _ _ G _ reg exc A mn P Q hp hq gp gq t big space ta tb oldp oldq x y cross
    obtain ⟨tg,tbnd,large,far⟩ := lim t _ (by omega)
      ((Nat.mul_le_mul_left _ (show L ≤ L+1000000000*(B+1) by omega)).trans space)
    have scale : 1000000000*(B+1) ≤ t := (Nat.le_add_left _ L).trans big
    obtain ⟨pos,_,loss⟩ := loss_scale B t scale
    obtain ⟨X,z,xl,xh,zl,zh,hJ,hN,hE,cap,dx,_⟩ := crossing_clamp G hd pos cross
    have small := (Nat.mul_le_mul_right _ he).trans
      (terminal_budget G gp h (by omega) ta large far)
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by have := card_le_univ A; omega)
    let Y := P t \ P x
    have xt : x ≤ t := cross.1
    have sub : Y ⊆ A := sdiff_subset.trans (hp.1.subset ta)
    have sz : Y.card ≤ t := (card_le_card (sdiff_subset : Y ⊆ P t)).trans (hp.1.card ta).le
    have opp := hq.1.subset (cross.2.1.trans tb)
    obtain ⟨K,core,edge,flag,_⟩ := two_core_resources G reg exc mn hp gp ta xt
    have inst := (localOrder V G reg A Y (Q y) sub opp t tg sz K core.1 core.2.1 core.2.2.1).2
      X z xl xh zl zh
    let u := (t:ℚ)/1000000
    have ht : 0 < (t:ℚ) := by exact_mod_cast pos
    have charge : cost G A (Q y) Y ≤ -(r.rho*r.E X+2*z)*t+u := by
      unfold cost u Y
      linarith only [loss,hN]
    have excess : (doubleExcess G K:ℚ)/2 ≤ (r.E X+z)*t+2*u := by
      have h := core_to_raw G edge small
      unfold rawExcess at h
      unfold u
      linarith only [loss,h,hE,ht]
    have charges := inst charge excess
    suffices detour : ∃ U : ℕ → Finset V, PrefixChain Y U Y.card ∧
        ∀ i ≤ Y.card, cost G A (Q y) (U i) ≤ r.J X*t-2*u by
      obtain ⟨U, chain, ok⟩ := detour
      refine ⟨U,chain,?_⟩
      intro i hi
      apply int_cost_lt G
      have w := ok i hi
      unfold u at w
      linarith only [loss,hJ,ht,w]
    apply charges
    intro late
    refine ⟨positive_charges G reg exc mn hp hq gq hd cross ta tb,?_,?_⟩
    · have hflags : ((K.filter (fun v => 0 < into G v (Y \ K))).card:ℚ) ≤
          (arcs G (P x) Y:ℚ) + (terminalIndices G P t).card + 4 := by exact_mod_cast flag
      have hsm : 10000000*(((terminalIndices G P t).card:ℚ)+4) ≤ t := by exact_mod_cast small
      change ((K.filter (fun v => 0 < into G v (Y \ K))).card:ℚ) ≤ r.B X*t+2*u
      unfold u Y at *
      linarith only [loss,hflags,hsm,cap,ht]
    · let H := K.filter fun v => 6 ≤ into G v K
      have hk : H ⊆ K := filter_subset _ _
      have ord : ∀ S, IsTwoCore G (Y \ H) S →
          SubsetOrders G A (Y \ H) S Q t ((t:ℚ)/10000000) := by
        intro S cs j hj neg
        have co : cost G A (Q j) (Y \ H) < 0 := by unfold cost; exact_mod_cast neg
        obtain ⟨U,chain,hU⟩ := (localOrder V G reg A (Y \ H) (Q j)
          (sdiff_subset.trans sub) (hq.1.subset (hj.trans tb)) t tg
          ((card_le_card sdiff_subset).trans sz) S cs.1 cs.2.1 cs.2.2.1).1 co
        refine ⟨U,chain,?_⟩
        intro i hi
        rw [show (t:ℚ)/10000000 = (t:ℚ)/1000000/10 by ring]
        exact hU i hi
      have high := interval_high_bound G reg exc mn hp hq gp xt ta tb core hk
        ((t:ℚ)/10000000) B r.old (by positivity) (by linarith only [ht]) late oldq ord
      have smallB : 1000000000*((B:ℚ)+1) ≤ t := by
        exact_mod_cast scale
      have card : (Y.card:ℚ)+x=t := by
        have hy : Y.card+x=t := by
          unfold Y
          rw [card_sdiff_of_subset (hp.1.mono xt ta),hp.1.card ta,hp.1.card (xt.trans ta)]
          omega
        exact_mod_cast hy
      change (arcs G H H:ℚ)/2 - (7/2)*(H.card:ℚ) - (69/100)*lowOmega G K (K \ H) ≤
        r.B X*t+2*u-(1-X)*t/2+u
      unfold Y at card
      unfold u
      linarith only [high,smallB,card,(abs_le.mp dx).1,loss,cap,ht,Nat.cast_nonneg (α:=ℚ) B]
  · intro top
    have dense : GoodDensity FewTerminals (1501/1000) := by
      convert top using 1
      norm_num
    obtain ⟨B,wt⟩ := dense
    refine ⟨B,?_⟩
    intro V _ _ G _ reg bad _ _ A ca cb mn
    have exc : ¬ ∃ S, Friendly G S := by
      rintro ⟨S, good⟩
      exact bad ⟨S, (official_iff G reg S).mpr good⟩
    obtain ⟨P,hp,good⟩ := has_few_terminals V G reg exc A ⟨ca,cb,mn⟩
    exact ⟨P,hp.1,hp.2,wt V G reg exc A ⟨ca,cb,mn⟩ P hp good⟩

#print axioms Assembled.graphPart
