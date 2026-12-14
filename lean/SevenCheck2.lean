import SevenTables
section
namespace SP7.VTable
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma all32 (i:Nat) (h:i<256):test tab32 3 2 i=true:=by
 have ok:∀j:Fin 256,test tab32 3 2 j.val=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma both4 (i:Nat) (h:i<256):(test tab42 4 2 i && test tab43 4 3 i)=true:=by
 have ok:∀j:Fin 256,(test tab42 4 2 j.val && test tab43 4 3 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma both5 (i:Nat) (h:i<256):(test tab52 5 2 i && test tab53 5 3 i)=true:=by
 have ok:∀j:Fin 256,(test tab52 5 2 j.val && test tab53 5 3 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma both6 (i:Nat) (h:i<256):(test tab63 6 3 i && test tab64 6 4 i)=true:=by
 have ok:∀j:Fin 256,(test tab63 6 3 j.val && test tab64 6 4 j.val)=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000000 in
lemma all74 (i:Nat) (h:i<256):test tab74 7 4 i=true:=by
 have ok:∀j:Fin 256,test tab74 7 4 j.val=true:=by
  intro j
  fin_cases j<;>as_aux_lemma=>decide +kernel
 exact ok ⟨i,h⟩
end SP7.VTable
end
