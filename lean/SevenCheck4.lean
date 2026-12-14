import SevenData
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open PlainBatch (Records args each)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000000 in
lemma checkedPlain (i:Fin 107):PlainBatch.valid (plainRow i.val)=true:=by
 fin_cases i<;>as_aux_lemma=>
  apply VP.fullRows
  ·intro j
   fin_cases j<;>as_aux_lemma=>decide +kernel
  ·decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000000 in
lemma fittedMid (i:Fin 107):
  fastRow plan (witnessAt i.val) (chargesAt i.val) ((plainRow i.val).map args)
   (jobsMid (candidateAt i.val))=true:=by
 fin_cases i<;>as_aux_lemma=>decide +kernel
end SP7.Batch
end
