import SevenBase
section
namespace D7Q.Stripe
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma runs (i:ℕ) (h:i<128):run3 i=true:=by
 have ok:∀j:Fin 128,run3 j.val=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
end D7Q.Stripe
end
section
namespace D7Q.Grouped
open Stripe
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma all7 (i:Nat) (hi:i<128):run7 i=true:=by
 have ok:∀j:Fin 128,run7 j.val=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,hi⟩
end D7Q.Grouped
namespace D7Q.Stripe
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma twin4 (i:ℕ) (h:i<128):(run4k2 i && run4k4 i)=true:=by
 have ok:∀j:Fin 128,(p42 j.val && p44 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 have a:=ok ⟨i,h⟩
 simp only [Bool.and_eq_true] at a ⊢
 have b:=@Grouped.Pos.ok q4 layer3 4 match4 (by decide)
 exact ⟨b a.1,b a.2⟩
lemma all4first (i:ℕ) (h:i<128):run4k2 i=true:=by
 have a:=twin4 i h
 simp only [Bool.and_eq_true] at a
 exact a.1
lemma all4last (i:ℕ) (h:i<128):run4k4 i=true:=by
 have a:=twin4 i h
 simp only [Bool.and_eq_true] at a
 exact a.2
end D7Q.Stripe
end
