import SevenBase
section
namespace D7Q.Stripe
def q5 (t:ℕ):=if t=1 then grid4k2 else grid4k4
lemma match5:Grouped.Pos.Match q5 layer4 5:=by
 intro t h l
 interval_cases t<;>rfl
def p52:=Grouped.Pos.pair q5 layer4 5 2 3 grid5k2
def p54:=Grouped.Pos.pair q5 layer4 5 4 5 grid5k4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma twin5 (i:ℕ) (h:i<128):(run5k2 i && run5k4 i)=true:=by
 have ok:∀j:Fin 128,(p52 j.val && p54 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 have a:=ok ⟨i,h⟩
 simp only [Bool.and_eq_true] at a ⊢
 have b:=@Grouped.Pos.ok q5 layer4 5 match5 (by decide)
 exact ⟨b a.1,b a.2⟩
lemma all5k2 (i:ℕ) (h:i<128):run5k2 i=true:=by
 have a:=twin5 i h
 simp only [Bool.and_eq_true] at a
 exact a.1
lemma all5k4 (i:ℕ) (h:i<128):run5k4 i=true:=by
 have a:=twin5 i h
 simp only [Bool.and_eq_true] at a
 exact a.2
def q6 (t:ℕ):=if t=1 then grid5k2 else grid5k4
lemma match6:Grouped.Pos.Match q6 layer5 6:=by
 intro t h l
 interval_cases t<;>rfl
def p62:=Grouped.Pos.pair q6 layer5 6 2 3 grid6k2
def p64:=Grouped.Pos.pair q6 layer5 6 4 5 grid6k4
def p66:=Grouped.Pos.pair q6 layer5 6 6 1 grid6k6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma twin6 (i:ℕ) (h:i<128):(run6k2 i && run6k4 i && run6k6 i)=true:=by
 have ok:∀j:Fin 128,(p62 j.val && p64 j.val && p66 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 have a:=ok ⟨i,h⟩
 simp only [Bool.and_eq_true] at a ⊢
 have b:=@Grouped.Pos.ok q6 layer5 6 match6 (by decide)
 exact ⟨⟨b a.1.1,b a.1.2⟩,b a.2⟩
lemma all6k2 (i:ℕ) (h:i<128):run6k2 i=true:=by
 have a:=twin6 i h
 simp only [Bool.and_eq_true] at a
 exact a.1.1
lemma all6k4 (i:ℕ) (h:i<128):run6k4 i=true:=by
 have a:=twin6 i h
 simp only [Bool.and_eq_true] at a
 exact a.1.2
lemma all6k6 (i:ℕ) (h:i<128):run6k6 i=true:=by
 have a:=twin6 i h
 simp only [Bool.and_eq_true] at a
 exact a.2
end D7Q.Stripe
end
