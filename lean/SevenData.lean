import SevenTables
section
open Finset
namespace D7Q.Grouped
def denom:ℤ:=49152000000000000000000000000
lemma floor_sum (f:ℕ→ℤ) (m:ℕ) (hm:0< m):
  (∑ i∈range m,f i/denom)≤(∑ i∈range m,f i)/denom∧
  (∑ i∈range m,f i)/denom≤(∑ i∈range m,f i/denom)+(m:ℤ) - 1:=by
 have step (a b:ℤ):a/denom+b/denom≤(a+b)/denom∧
   (a+b)/denom≤a/denom+b/denom+1:=by
  unfold denom
  omega
 induction m with
 | zero=>omega
 | succ m ih=>
  by_cases h:m=0
  ·simp [h]
  have prev:=ih (by omega)
  have add:=step (∑ i∈range m,f i) (f m)
  rw [sum_range_succ,sum_range_succ]
  omega
lemma nearest_squeeze {l a u h:ℤ} (hh:0<h) (hl:l≤a) (hu:a≤u)
  (same:nearest l h=nearest u h):nearest a h=nearest l h:=by
 have mono:Monotone (fun x=>nearest x h):=by
  intro x y hxy
  exact Int.ediv_le_ediv (by omega:0<2*h)
   (add_le_add_left (mul_le_mul_of_nonneg_right hxy (by decide:0≤G)) _)
 exact le_antisymm ((mono hu).trans same.ge) (mono hl)
def full (d r n:ℕ):=
 sSpec (recursiveCell d (rGrid (d-1)) r) n
def pos (d k n:ℕ):=∑ j∈range (k-1),full d (j+2) n
def neg (d k n:ℕ):=∑ j∈range k,full d (d-j) n
private lemma raw_eq (d:ℕ) (hd:4≤d) (r n:ℕ):
  rGrid d r n=sc24 - full d r n/denom:=by
 match d with
 | d+3=>
  rw [rGrid]
  rfl
lemma pos_nearest (d k:ℕ) (hd:4≤d) (hk:2≤k) (i:ℤ) (hi:65536≤ i)
  (same:nearest (pos d k (i-65536).natAbs/denom - ((k:ℤ)-2)) (5*10^23*d)=
   nearest (pos d k (i-65536).natAbs/denom) (5*10^23*d)):
  reflectL d (rGrid d) k i=nearest (pos d k (i-65536).natAbs/denom) (5*10^23*d):=by
 let n:=(i-65536).natAbs
 have shape:(∑ j∈range k,(sc24 - reflectedRaw d (rGrid d) (j+1) i))=
   ∑ j∈range (k-1),full d (j+2) n/denom:=by
  conv_lhs=>rw [show k=k-1+1 by omega,sum_range_succ']
  simp only [reflectedRaw,if_neg (not_lt.mpr hi),Nat.zero_add,
   rawGrid_one d (by omega),sub_self,add_zero]
  apply sum_congr rfl
  intro j _
  rw [raw_eq d hd,sub_sub_cancel]
 rw [reflectL,shape,←same]
 have t:=floor_sum (fun j=>full d (j+2) n) (k-1) (by omega)
 apply nearest_squeeze (by positivity) _ _ same
 ·change pos d k n/denom - ((k:ℤ)-2)≤_
  unfold pos
  omega
 ·exact t.1
lemma neg_nearest (d k:ℕ) (hd:4≤d) (hk:1≤k) (ku:k≤d) (i:ℤ) (hi:i<65536)
  (same:nearest (k*sc24 - neg d k (i-65536).natAbs/denom) (5*10^23*d)=
   nearest (k*sc24 - neg d k (i-65536).natAbs/denom+((k:ℤ)-1)) (5*10^23*d)):
  reflectL d (rGrid d) k i=
   nearest (k*sc24 - neg d k (i-65536).natAbs/denom) (5*10^23*d):=by
 let n:=(i-65536).natAbs
 have shape:(∑ j∈range k,(sc24 - reflectedRaw d (rGrid d) (j+1) i))=
   k*sc24 - ∑ j∈range k,full d (d-j) n/denom:=by
  have z:(∑ _j∈range k,sc24)=(k:ℤ)*sc24:=by simp
  rw [←z,←sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hj':=mem_range.mp hj
  rw [reflectedRaw,if_pos hi,sub_sub_cancel,show d-(j+1)+1=d-j by omega,raw_eq d hd]
 rw [reflectL,shape]
 have t:=floor_sum (fun j=>full d (d-j) n) k (by omega)
 apply nearest_squeeze (by positivity) _ _ same
 ·exact sub_le_sub_left t.1 _
 ·change (k:ℤ)*sc24 - _≤(k:ℤ)*sc24 - neg d k n/denom+_
  unfold neg
  omega
end D7Q.Grouped
end
section
open Finset
namespace D7Q.Grouped
private lemma prev_k (d k:ℕ) (hd:4≤d) (hu:d≤7)
  (hk:0<k) (kl:k<d) (j:ℕ):
  prevEval d (rGrid (d-1)) k j=higherQ (rGrid (d-1) k) (j*higherRoot d):=by
 rw [prevEval,if_neg hk.ne',if_neg (not_le.mpr kl),higherQ_eq,
  Nat.cast_mul,higherRoot_eq d hd hu,cubicArg]
private lemma prev_one (d:ℕ) (hd:4≤d) (j:ℕ):
  prevEval d (rGrid (d-1)) 1 j=1000000000000000000000000:=by
 rw [prevEval,if_neg (by decide),if_neg (by omega),funext (rawGrid_one (d-1) (by omega))]
 unfold residualEval
 split
 ·rfl
 ·have h (i:ℕ) (u:ℤ):
    cubicNumerator (fun _=> sc24) i u=sc24*(6*sc24^3):=by
   unfold cubicNumerator
   ring
  rw [cubicRaw,h,Int.mul_ediv_cancel _ (by decide)]
  rfl
private lemma pos_values (d k:ℕ) (hd:4≤d) (hu:d≤7)
  (hk:2≤k) (kl:k<d) (j:ℕ):
  (∑ t∈range (k-1),recursiveValue d (rGrid (d-1)) (t+2) j)=
   groupValue d halfRaw (rGrid (d-1) k) true j:=by
 let f:=fun a=>prevEval d (rGrid (d-1)) (a+1) j
 have h:(∑ t∈range (k-1),
   (prevEval d (rGrid (d-1)) (t+2-1) j - prevEval d (rGrid (d-1)) (t+2) j))=
   f 0 - f (k-1):=by
  simpa only [f,show ∀t:ℕ,t+2-1=t+1 by intro t;omega] using
   sum_range_sub' f (k-1)
 simp only [recursiveValue,←mul_sum,h,f,groupValue,Int.ofNat_eq_natCast,
  show k-1+1=k by omega,if_true]
 rw [prev_one d hd,prev_k d k hd hu (by omega) kl]
private lemma neg_values (d k:ℕ) (hd:4≤d) (hu:d≤7)
  (hk:1≤k) (kl:k<d) (j:ℕ):
  (∑ t∈range k,recursiveValue d (rGrid (d-1)) (d-t) j)=
   groupValue d halfRaw (rGrid (d-1) (d-k)) false j:=by
 let f:=fun a=>prevEval d (rGrid (d-1)) (d-a) j
 have h:(∑ t∈range k,
   (prevEval d (rGrid (d-1)) (d-t-1) j - prevEval d (rGrid (d-1)) (d-t) j))=
   f k - f 0:=by
  simpa only [f,Nat.sub_sub] using sum_range_sub f k
 have z:prevEval d (rGrid (d-1)) d j=0:=by
  rw [prevEval,if_neg (by omega),if_pos le_rfl]
 simp only [recursiveValue,←mul_sum,h,f,Nat.sub_zero,z,sub_zero,groupValue,Int.ofNat_eq_natCast,
  Bool.false_eq_true,if_false]
 rw [prev_k d (d-k) hd hu (by omega) (by omega)]
private lemma combined (d m:ℕ) (rank:ℕ→ℕ) (q:ℕ→ℤ) (side:Bool)
  (value:∀j,
   (∑ t∈range m,recursiveValue d (rGrid (d-1)) (rank t) j)=
    groupValue d halfRaw q side j) (n:ℕ):
  (∑ t∈range m,full d (rank t) n)=sSpec (groupCell d halfRaw q side) n:=by
 unfold full sSpec
 rw [sum_comm]
 apply sum_congr rfl
 intro a _
 simp only [recursiveCell,sum_add_distrib,←mul_sum,value,groupCell]
lemma pos_eq (d k:ℕ) (hd:4≤d) (hu:d≤7) (hk:2≤k) (kl:k<d)
  {p q:ℕ→ℤ} (hp:p=halfRaw) (hq:q=rGrid (d-1) k) (n:ℕ):
  pos d k n=sSpec (groupCell d p q true) n:=by
 subst p q
 exact combined d (k-1) (fun t=>t+2) _ true (pos_values d k hd hu hk kl) n
lemma neg_eq (d k:ℕ) (hd:4≤d) (hu:d≤7) (hk:1≤k) (kl:k<d)
  {p q:ℕ→ℤ} (hp:p=halfRaw) (hq:q=rGrid (d-1) (d-k)) (n:ℕ):
  neg d k n=sSpec (groupCell d p q false) n:=by
 subst p q
 exact combined d k (fun t=>d-t) _ false (neg_values d k hd hu hk kl) n
private lemma check7_pos (a:ℤ) (h:check7 true a=true):
  nearest (a/denom - ((4:ℤ)-2)) (5*10^23*7)=nearest (a/denom) (5*10^23*7):=by
 exact eq_of_beq h
private lemma check7_neg (a:ℤ) (h:check7 false a=true):
  nearest (4*sc24 - a/denom) (5*10^23*7)=
   nearest (4*sc24 - a/denom+((4:ℤ)-1)) (5*10^23*7):=by
 exact (eq_of_beq h).symm
lemma loss7_pos {p q:ℕ→ℤ} (hp:p=halfRaw) (hq:q=rGrid 6 4)
  (i:ℤ) (hi:65536≤ i) {a:ℤ}
  (ha:a=sSpec (groupCell 7 p q true) (i-65536).natAbs)
  (h:check7 true a=true):
  reflectL 7 (rGrid 7) 4 i=value7 true a:=by
 have e:a=pos 7 4 (i-65536).natAbs:=ha.trans
  (pos_eq 7 4 (by decide) (by decide) (by decide) (by decide) hp hq _).symm
 rw [e] at h ⊢
 exact pos_nearest 7 4 (by decide) (by decide) i hi (check7_pos _ h)
lemma loss7_neg {p q:ℕ→ℤ} (hp:p=halfRaw) (hq:q=rGrid 6 3)
  (i:ℤ) (hi:i<65536) {a:ℤ}
  (ha:a=sSpec (groupCell 7 p q false) (i-65536).natAbs)
  (h:check7 false a=true):
  reflectL 7 (rGrid 7) 4 i=value7 false a:=by
 have e:a=neg 7 4 (i-65536).natAbs:=ha.trans
  (neg_eq 7 4 (by decide) (by decide) (by decide) (by decide) hp hq _).symm
 rw [e] at h ⊢
 exact neg_nearest 7 4 (by decide) (by decide) (by decide) i hi (check7_neg _ h)
open Stripe
end D7Q.Grouped
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open VTable
open D7Q.Across (contribution massQ_eq loss_eq correction F_eq P_eq)
open Stripe (LayerCorrect)
open Finset
def Layers:=∀d:ℕ,2≤d→d≤6→LayerCorrect d (layer d)
def Good (z:Job):=3≤z.a.d∧z.a.d≤7∧
 addThese (VXJoin.scalar z.a z.k) 700 0=(z.n:ℤ)
def matchesJob (w:Witness) (i j:Kind) (z:Job):=decide (
 i.degree=z.a.d∧nodeK i=z.k∧j.degree=z.a.j∧pieces i j=z.a.m∧
 1≤nodeK i∧nodeK i< i.degree∧(i.degree=7→nodeK i=4)∧
 certifiedC i.degree=(z.a.c:ℤ)∧(PlainBatch.endpoint w i true).2=z.a.v∧
 (PlainBatch.endpoint w ⟨7,3,false⟩ false).1=z.a.x∧(PlainBatch.endpoint w j false).1=z.a.y)
open VTable
lemma fastGood {b:Payload} {d k:ℕ} (acc:Accurate b d k) (lo:3≤d) (hi:d≤7)
  {xs:List Job} (h:fastRun b d k xs=true):∀z∈xs,Good z:=by
 intro z hz
 have ok:=List.all_eq_true.mp h z hz
 simp only [fastTest,Norm.passes_eq,Bool.and_eq_true,beq_iff_eq] at ok
 obtain ⟨⟨rfl,rfl⟩,pass⟩:=ok
 exact ⟨lo,hi,VFastJoin.checked acc lo hi pass⟩
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
def has (w:Witness) (ps:List Args) (xs:List Job) (i j:Kind):Bool:=
 if Middle.simple (i,j) then PlainBatch.present w ps (i,j)
 else kinds.any (Region.same j) && (xs.find? (matchesJob w i j)).isSome
def amount (w:Witness) (ps:List Args) (xs:List Job) (i j:Kind):ℤ:=
 if Middle.simple (i,j) then PlainBatch.sumOf w ps i j
 else match xs.find? (matchesJob w i j) with
  | none=>0
  | some z=>z.n
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
lemma extend {w:Witness} {vs:List ℕ} {ws:List Witness} {rows:List (List ℕ)}
  (a:rowTest bufferedColumn w vs=true) (b:allPaired (rowTest bufferedColumn) ws rows=true):
  allPaired (rowTest bufferedColumn) (w::ws) (vs::rows)=true:=by
 rw [allPaired,a,b]
 rfl
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open VTable
structure Tables:Prop where
 a32:Accurate tab32 3 2
 a42:Accurate tab42 4 2
 a43:Accurate tab43 4 3
 a52:Accurate tab52 5 2
 a53:Accurate tab53 5 3
 a63:Accurate tab63 6 3
 a64:Accurate tab64 6 4
 a74:Accurate tab74 7 4
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
structure Family where
 j32:List Job
 j42:List Job
 j43:List Job
 j52:List Job
 j53:List Job
 j63:List Job
 j64:List Job
 j74:List Job
def Family.pick (x:Family) (i:Kind):List Job:=
 if i.degree=3∧nodeK i=2 then x.j32 else
 if i.degree=4∧nodeK i=2 then x.j42 else
 if i.degree=4∧nodeK i=3 then x.j43 else
 if i.degree=5∧nodeK i=2 then x.j52 else
 if i.degree=5∧nodeK i=3 then x.j53 else
 if i.degree=6∧nodeK i=3 then x.j63 else
 if i.degree=6∧nodeK i=4 then x.j64 else
 x.j74
structure Passed (x:Family):Prop where
 p32:∀z∈x.j32,Good z
 p42:∀z∈x.j42,Good z
 p43:∀z∈x.j43,Good z
 p52:∀z∈x.j52,Good z
 p53:∀z∈x.j53,Good z
 p63:∀z∈x.j63,Good z
 p64:∀z∈x.j64,Good z
 p74:∀z∈x.j74,Good z
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 15000 in
lemma Passed.pick {x:Family} (h:Passed x) (i:Kind):∀z∈x.pick i,Good z:=by
 unfold Family.pick
 split
 ·exact h.p32
 split
 ·exact h.p42
 split
 ·exact h.p43
 split
 ·exact h.p52
 split
 ·exact h.p53
 split
 ·exact h.p63
 split
 ·exact h.p64
 exact h.p74
def address (i:Kind):=8*i.degree+2*i.level+i.flag.toNat
def offsetAt (i j:Kind):=6*(64*address i+address j)
def hits (w:Witness) (ps:List Args) (x:Family):Nat:=
 kinds.foldr (fun i a=>kinds.foldr (fun j t=>
  let k:=if Middle.simple (i,j) then ps.findIdx (PlainBatch.fits w i j)
   else (x.pick i).findIdx (matchesJob w i j)
  t+((k%64)<<<offsetAt i j)) a) 0
def skip (r:Nat) (i j:Kind):=(r>>>offsetAt i j)%64
def fastEdge (r:Nat) (w:Witness) (ps:List Args) (x:Family) (e:Direction) (s:ℕ):Bool:=
 has w (ps.drop (skip r e.1 e.2)) ((x.pick e.1).drop (skip r e.1 e.2)) e.1 e.2 && has w (ps.drop (skip r e.2 e.1)) ((x.pick e.2).drop (skip r e.2 e.1)) e.2 e.1 &&
  decide (amount w (ps.drop (skip r e.1 e.2)) ((x.pick e.1).drop (skip r e.1 e.2)) e.1 e.2+amount w (ps.drop (skip r e.2 e.1)) ((x.pick e.2).drop (skip r e.2 e.1)) e.2 e.1≤100*(s:ℤ))
def fastRow (r:Nat) (w:Witness) (vs:List ℕ) (ps:List Args) (x:Family):=
 allPaired (fastEdge r w ps x) typePairs vs
open VTable
structure JobInput where
 v0:Int
 v1:Int
 v2:Int
 x0:Int
 x1:Int
 x2:Int
 x3:Int
 x4:Int
 values:Nat
def JobInput.val (q:JobInput) (n:Nat):=(q.values>>>(31*n)) &&& 0x7fffffff
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def jobBlock (q:JobInput) (d k start n z:Nat):List Job:=
 let scale:=if d=3 then 57735026 else if d=4 then 35355339
  else if d=5 then 25819888 else if d=6 then 20412414 else 16903085
 (List.range n).map fun i=>
  let b:=z>>>(12*i)
  let j:=b % 8
  let m:=(b>>>3) % 16
  let v:=(b>>>7) % 4
  let y:=(b>>>9) % 8
  let u:=if v=0 then q.v0 else if v=1 then q.v1 else q.v2
  let t:=if y=0 then q.x0 else if y=1 then q.x1 else if y=2 then q.x2 else if y=3 then q.x3 else q.x4
  ⟨⟨d,j,m,scale,u,q.x0,t⟩,k,q.val (start+i)⟩
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open VTable
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def jobsEnd (q:JobInput):Family:=
 ⟨jobBlock q 3 2 0 3 0xb00a042++jobBlock q 3 2 3 4 0xf00e00d00c,
  jobBlock q 4 2 7 5 0xe00d00c00b00a++jobBlock q 4 2 12 1 0x27,
  jobBlock q 4 3 13 3 0xb00a042++jobBlock q 4 3 16 4 0xf00e00d00c,
  jobBlock q 5 2 20 6 0xf00e00d00c00b00a,
  jobBlock q 5 3 26 3 0xb00a042++jobBlock q 5 3 29 5 0xf00e02600d00c,
  jobBlock q 6 3 34 3 0xb00a042++jobBlock q 6 3 37 3 0x2500d00c++jobBlock q 6 3 40 3 0x2700e026++jobBlock q 6 3 43 1 0xf,
  jobBlock q 6 4 44 3 0xb00a042++jobBlock q 6 4 47 4 0xf00e00d00c,
  jobBlock q 7 4 51 3 0xb00a042++jobBlock q 7 4 54 3 0xd02400c++jobBlock q 7 4 57 3 0xf00e026⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def jobsMid (q:JobInput):Family:=
 ⟨jobBlock q 3 2 0 1 0x842++jobBlock q 3 2 1 4 0x60c00b60b00a++jobBlock q 3 2 5 4 0xd40d00c40c++jobBlock q 3 2 9 3 0xf00e20e++jobBlock q 3 2 12 1 0x42,
  jobBlock q 4 2 13 4 0x10b70b10a90a++jobBlock q 4 2 17 4 0x50d10c50c70c++jobBlock q 4 2 21 3 0x10e30e10d++jobBlock q 4 2 24 1 0x127,
  jobBlock q 4 3 25 1 0x842++jobBlock q 4 3 26 4 0x60c00b60b00a++jobBlock q 4 3 30 4 0xd40d00c40c++jobBlock q 4 3 34 3 0xf00e20e,
  jobBlock q 5 2 37 4 0x10b70b10a90a++jobBlock q 5 2 41 4 0x50d10c50c70c++jobBlock q 5 2 45 4 0x10f10e30e10d++jobBlock q 5 2 49 4 0xb60b00a80a++jobBlock q 5 2 53 4 0x40d00c40c60c++jobBlock q 5 2 57 4 0xf00e20e00d,
  jobBlock q 5 3 61 1 0x842++jobBlock q 5 3 62 4 0x60c00b60b00a++jobBlock q 5 3 66 4 0xd40d00c40c++jobBlock q 5 3 70 3 0xf00e226++jobBlock q 5 3 73 1 0x42,
  jobBlock q 6 3 74 1 0x8c2++jobBlock q 6 3 75 4 0x68c08b68b08a++jobBlock q 6 3 79 3 0x48d08c48c++jobBlock q 6 3 82 1 0xa5++jobBlock q 6 3 83 2 0x8e2a6++jobBlock q 6 3 85 1 0xa7++jobBlock q 6 3 86 1 0xc2++jobBlock q 6 3 87 1 0x8d++jobBlock q 6 3 88 1 0x842++jobBlock q 6 3 89 4 0x60c00b60b00a++jobBlock q 6 3 93 4 0xd40d00c40c++jobBlock q 6 3 97 3 0xf00e20e++jobBlock q 6 3 100 1 0x42,
  jobBlock q 6 4 101 1 0x842++jobBlock q 6 4 102 4 0x60c00b60b00a++jobBlock q 6 4 106 4 0xd40d00c40c++jobBlock q 6 4 110 3 0xf00e20e,
  jobBlock q 7 4 113 1 0x842++jobBlock q 7 4 114 4 0x60c00b60b00a++jobBlock q 7 4 118 3 0x40d00c424++jobBlock q 7 4 121 3 0xe22600d++jobBlock q 7 4 124 1 0xf++jobBlock q 7 4 125 1 0x42⟩
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def tests (fam:Family):Prop:=
 fastRun tab32 3 2 fam.j32=true∧
 fastRun tab42 4 2 fam.j42=true∧
 fastRun tab43 4 3 fam.j43=true∧
 fastRun tab52 5 2 fam.j52=true∧
 fastRun tab53 5 3 fam.j53=true∧
 fastRun tab63 6 3 fam.j63=true∧
 fastRun tab64 6 4 fam.j64=true∧
 fastRun tab74 7 4 fam.j74=true
lemma goodJobs (fam:Family) (t:Tables) (h:tests fam):Passed fam:=by
 obtain ⟨h32,h42,h43,h52,h53,h63,h64,h74⟩:=h
 exact ⟨fastGood t.a32 (by decide) (by decide) h32,
  fastGood t.a42 (by decide) (by decide) h42,
  fastGood t.a43 (by decide) (by decide) h43,
  fastGood t.a52 (by decide) (by decide) h52,
  fastGood t.a53 (by decide) (by decide) h53,
  fastGood t.a63 (by decide) (by decide) h63,
  fastGood t.a64 (by decide) (by decide) h64,
  fastGood t.a74 (by decide) (by decide) h74⟩
open D7Q
open D7Q.Across (atPoint arg)
def vec (f:Nat→Int):Array Int:=Id.run do
 let mut a:=Array.emptyWithCapacity 131073
 for i in [0:131073] do
  a:=a.push (f i)
 return a
def normC:=vec (getC SP7.cached)
def normP:=vec (getP SP7.cached)
def F:=D7Q.interp fun i=>normC[i]?.getD 0
def P:=D7Q.interp fun i=>normP[i]?.getD 0
def qSum (m:Nat) (q:Int→Int) (d c u t:Int):Nat→Int→Int→Int
 | 0,_,s=> s
 | n+1,fb,s=>
  let a:=atPoint m u t n
  let fa:=F a
  let w:=max 0 (fb-fa-4)
  let v:=if w=0 then 0 else ((max 0 (q (arg d c u a)-6))*w).tdiv 100000000
  qSum m q d c u t n fa (s+v)
def qTerm (q b:Int→Int) (d j m:Nat) (c v x y:Int) (n:Nat):Int:=
 let z:=v - (2*(Int.ofNat n)+1)*500000
 let u:=Common.minimum d x z
 let t:=Common.threshold d j y z
 let base:=100000000 - F u+2 - b u+6
 let cost:=base - qSum m q d c u t m (F (atPoint m u t m)) 0
 ((P z+2)*max 0 cost+100000000 - 1).tdiv 100000000
def qMake (b:Payload):Array Nat:=Id.run do
  let mut out:=Array.emptyWithCapacity 131073
  for i in [0:256] do
   let word:=b.words i
   for j in [0:512] do
    out:=out.push (lane 81 word j)
  return out.push b.last
def qFn (a:Array Nat):Job→Nat:=
 let q:=D7Q.interp fun i=>Int.ofNat (a[i]?.getD 0 &&& low 27)
 let r:=D7Q.interp fun i=>Int.ofNat ((a[i]?.getD 0)>>>27)
 fun z=>let t:=z.a
        (addThese (qTerm q r t.d t.j t.m t.c t.v t.x t.y) 700 0).toNat
def mem32:=qMake tab32
def gen32:=qFn mem32
def mem42:=qMake tab42
def gen42:=qFn mem42
def mem43:=qMake tab43
def gen43:=qFn mem43
def mem52:=qMake tab52
def gen52:=qFn mem52
def mem53:=qMake tab53
def gen53:=qFn mem53
def mem63:=qMake tab63
def gen63:=qFn mem63
def mem64:=qMake tab64
def gen64:=qFn mem64
def mem74:=qMake tab74
def gen74:=qFn mem74
def suggestBatch (x:Family):Nat:=
 (x.j32.map gen32++x.j42.map gen42++x.j43.map gen43++x.j52.map gen52++
  x.j53.map gen53++x.j63.map gen63++x.j64.map gen64++x.j74.map gen74).foldr
   (fun n z=>n+(z<<<31)) 0
def qPlain (p:PB.Params) (i:Nat):Int:=
 let u:=P (PB.z p i)+2
 let v:=100000002-F (PB.t p i)
 (u*max 0 v+99999999).tdiv 100000000
def input0:JobInput:=⟨-84162105,-84162105,-84162105,-84162142,-84162142,-84162142,-84162142,-84162142,0⟩
def data0:={input0 with values:=eval% suggestBatch (jobsEnd input0)}
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma finished0:tests (jobsEnd data0):=by
 unfold tests
 repeat' apply And.intro
 all_goals decide +kernel
end SP7.Batch
end
section
namespace D7Q.VP
open PlainBatch (Records args)
open SP7.PB (Params)
def cell (a b x v:Int) (w:Nat):Params×Nat:=
 (⟨a,b,x,v,w % 1024⟩,(w>>>10) % 2147483648)
def outer (x0 v0:Int) (z:Nat):Records:=
 [cell 591359135 582842712 x0 v0 (z>>>0),
 cell 386370330 373205080 x0 v0 (z>>>41),
 cell 300000000 282842712 x0 v0 (z>>>82),
 cell 238987659 217060133 x0 v0 (z>>>123),
 cell 200000000 173205080 x0 v0 (z>>>164),
 cell 316227766 300000000 x0 v0 (z>>>205),
 cell 280251707 261803398 x0 v0 (z>>>246),
 cell 258136175 237979589 x0 v0 (z>>>287),
 cell 211820492 186729540 x0 v0 (z>>>328),
 cell 196211650 168816503 x0 v0 (z>>>369),
 cell 185973486 156799674 x0 v0 (z>>>410),
 cell 181491539 151456854 x0 v0 (z>>>451),
 cell 170518896 138118405 x0 v0 (z>>>492),
 cell 163184982 128954791 x0 v0 (z>>>533)]
def inner (x0 x1 x2 x3 x4 v0 v1:Int) (z:Nat):Records:=
 [cell 591359135 582842712 x3 v0 (z>>>0),
 cell 386370330 373205080 x3 v0 (z>>>41),
 cell 591359135 582842712 x0 v0 (z>>>82),
 cell 386370330 373205080 x0 v0 (z>>>123),
 cell 591359135 582842712 x4 v1 (z>>>164),
 cell 591359135 582842712 x0 v1 (z>>>205),
 cell 300000000 282842712 x3 v1 (z>>>246),
 cell 238987659 217060133 x3 v1 (z>>>287),
 cell 300000000 282842712 x0 v1 (z>>>328),
 cell 238987659 217060133 x0 v1 (z>>>369),
 cell 386370330 373205080 x4 v1 (z>>>410),
 cell 386370330 373205080 x0 v1 (z>>>451),
 cell 200000000 173205080 x3 v1 (z>>>492),
 cell 200000000 173205080 x0 v1 (z>>>533),
 cell 591359135 582842712 x4 v0 (z>>>574),
 cell 300000000 282842712 x3 v0 (z>>>615),
 cell 238987659 217060133 x3 v0 (z>>>656),
 cell 300000000 282842712 x0 v0 (z>>>697),
 cell 238987659 217060133 x0 v0 (z>>>738),
 cell 386370330 373205080 x4 v0 (z>>>779),
 cell 200000000 173205080 x3 v0 (z>>>820),
 cell 200000000 173205080 x0 v0 (z>>>861),
 cell 386370330 373205080 x2 v0 (z>>>902),
 cell 316227766 300000000 x2 v0 (z>>>943),
 cell 316227766 300000000 x0 v0 (z>>>984),
 cell 280251707 261803398 x1 v0 (z>>>1025),
 cell 280251707 261803398 x0 v0 (z>>>1066),
 cell 258136175 237979589 x0 v0 (z>>>1107),
 cell 238987659 217060133 x2 v1 (z>>>1148),
 cell 211820492 186729540 x2 v1 (z>>>1189),
 cell 211820492 186729540 x0 v1 (z>>>1230),
 cell 196211650 168816503 x1 v1 (z>>>1271),
 cell 196211650 168816503 x0 v1 (z>>>1312),
 cell 185973486 156799674 x0 v1 (z>>>1353),
 cell 200000000 173205080 x2 v1 (z>>>1394),
 cell 181491539 151456854 x2 v1 (z>>>1435),
 cell 181491539 151456854 x0 v1 (z>>>1476),
 cell 170518896 138118405 x1 v1 (z>>>1517),
 cell 170518896 138118405 x0 v1 (z>>>1558),
 cell 163184982 128954791 x0 v1 (z>>>1599),
 cell 238987659 217060133 x2 v0 (z>>>1640),
 cell 211820492 186729540 x2 v0 (z>>>1681),
 cell 211820492 186729540 x0 v0 (z>>>1722),
 cell 196211650 168816503 x1 v0 (z>>>1763),
 cell 196211650 168816503 x0 v0 (z>>>1804),
 cell 185973486 156799674 x0 v0 (z>>>1845),
 cell 200000000 173205080 x2 v0 (z>>>1886),
 cell 181491539 151456854 x2 v0 (z>>>1927),
 cell 181491539 151456854 x0 v0 (z>>>1968),
 cell 170518896 138118405 x1 v0 (z>>>2009),
 cell 170518896 138118405 x0 v0 (z>>>2050),
 cell 163184982 128954791 x0 v0 (z>>>2091)]
def suggestPlain (xs:Records) (counts:Nat):Nat:=Id.run do
 let mut output:=0
 let mut j:=0
 for r in xs do
  let c:=(counts>>>(10*j)) % 1024
  let p:={r.1 with count:=c}
  let v:=(addThese (SP7.Batch.qPlain p) 700 0).toNat
  output:=output+((c+(v<<<10))<<<(41*j))
  j:=j+1
 return output
lemma fullRows (a:Records)
  (h:∀i:Fin 13,PlainBatch.valid ((a.drop (4*i.val)).take 4)=true)
  (len:a.length≤52):PlainBatch.valid a=true:=by
 unfold PlainBatch.valid
 apply List.all_eq_true.mpr
 intro x hx
 obtain ⟨n,hn,rfl⟩:=List.mem_iff_getElem.mp hx
 let i:Fin 13:=⟨n/4,by omega⟩
 have m:a[n]∈(a.drop (4*i.val)).take 4:=by
  apply List.mem_iff_getElem.mpr
  have hq:i.val=n/4:=rfl
  have lt:n % 4<((a.drop (4*i.val)).take 4).length:=by
   rw [List.length_take,List.length_drop]
   omega
  refine ⟨n%4,lt,?_⟩
  rw [List.getElem_take,List.getElem_drop]
  congr 1
  omega
 exact List.all_eq_true.mp (h i) _ m
open PlainBatch (Records args each)
def line0:=outer (-84162142) (-84162105) (eval% suggestPlain (outer (-84162142) (-84162105) 0) 0xa0e578860e7a1b855d3843ddb5e5203648a)
def plain00:=line0.map args
set_option maxRecDepth 22000 in
set_option maxHeartbeats 30000000 in
lemma plain00_ok:∀a∈plain00,validates a:=each line0 (fullRows line0 (by intro i;fin_cases i<;>as_aux_lemma=>decide +kernel) (by decide +kernel))
end D7Q.VP
end
section
namespace D7Q.VP
open PlainBatch (Records args each)
def line108:=outer 46769865 46769894 (eval% suggestPlain (outer 46769865 46769894 0) 0x9823881df6749a65312e421c75b11835489)
def plain108:=line108.map args
set_option maxRecDepth 22000 in
set_option maxHeartbeats 30000000 in
lemma plain108_ok:∀a∈plain108,validates a:=each line108 (fullRows line108 (by intro i;fin_cases i<;>as_aux_lemma=>decide +kernel) (by decide +kernel))
end D7Q.VP
end
section
namespace SP7.Batch
def input108:JobInput:=⟨46769894,46769894,46769894,46769865,46769865,46769865,46769865,46769865,0⟩
def data108:={input108 with values:=eval% suggestBatch (jobsEnd input108)}
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
lemma finished108:tests (jobsEnd data108):=by
 unfold tests
 repeat' apply And.intro
 all_goals decide +kernel
end SP7.Batch
end
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open PlainBatch (Records args each)
def midCoords (n:Nat):List Int×Nat:=
 let w:=grid.getD (n+1) ⟨0,0,0,0⟩
 let a (d k:Nat):=(PlainBatch.endpoint w ⟨d,k,false⟩ true).2
 let b (d k:Nat):=(PlainBatch.endpoint w ⟨d,k,false⟩ false).1
 let xs:=VP.inner (b 7 3) (b 6 2) (b 4 1) (b 3 0) (b 2 0) (a 7 3) (a 3 0) 0
 let c:=xs.foldr (fun r acc=>
  let mask:=units 81 700 - geBits 700 (PB.cIdx r.1) (fill 700 131072)
  (if mask=0 then 0 else mask.log2/81+1)+(acc<<<10)) 0
 ([a 7 3,a 6 2,a 4 1,b 7 3,b 6 2,b 4 1,b 3 0,b 2 0,a 3 0],c)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def coords:List (List Int×Nat):=eval% (List.range 107).map midCoords
def entryAt (i:Nat):JobInput×Int×Nat:=
 let x:=coords.getD i ([],0)
 let f (n:Nat):=x.1.getD n 0
 (⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,0⟩,f 8,x.2)
def plainAt (i z:Nat):=
 let (q,v,_):=entryAt i
 VP.inner q.x0 q.x1 q.x2 q.x3 q.x4 q.v0 v z
def propose (i:Nat):Nat×Nat:=
 (suggestBatch (jobsMid (entryAt i).1),VP.suggestPlain (plainAt i 0) (entryAt i).2.2)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 900000000 in
def proposed:List (Nat×Nat):=eval% (List.range 107).map propose
def candidateAt (i:Nat):={ (entryAt i).1 with values:=(proposed.getD i (0,0)).1 }
def plainRow (i:Nat):=plainAt i (proposed.getD i (0,0)).2
def witnessAt (i:Nat):=grid.getD (i+1) ⟨0,0,0,0⟩
def chargesAt (i:Nat):=sampled.getD (i+1) []
set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
def plan:Nat:=eval% hits (witnessAt 49) ((plainRow 49).map args) (jobsMid (candidateAt 49))
end SP7.Batch
end
