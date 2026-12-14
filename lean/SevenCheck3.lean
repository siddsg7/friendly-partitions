import SevenData
section
open D7Cert D7Mod D7Q
namespace SP7.Batch
open PlainBatch (Records args each)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 3500000000 in
lemma checkedMid (i:Fin 107):tests (jobsMid (candidateAt i.val)):=by
 fin_cases i<;>as_aux_lemma=>
  unfold tests
  repeat' apply And.intro
  all_goals as_aux_lemma=>decide +kernel
end SP7.Batch
end
