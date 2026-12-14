import SevenBase
section
namespace SP7.VTable
def make32 (d k j:Nat):=Id.run do
 let mut x:=0
 for l in [0:512] do
  let i:=512*j+l
  let a:=(Q d k i).toNat+((B d k i).toNat<<<27)
  x:=x ||| (a<<<(81*l))
 return x
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values32:List Nat:=eval% (List.range 256).map (make32 3 2)
def w32 (i:Nat):=values32.getD i 0
def tq32:Nat:=eval% VG.Fast.packT (mq w32 100000000)
def tb32:Nat:=eval% VG.Fast.packT (mb w32 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab32:Payload:=⟨w32,100000000,tq32,tb32,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values42:List Nat:=eval% (List.range 256).map (make32 4 2)
def w42 (i:Nat):=values42.getD i 0
def tq42:Nat:=eval% VG.Fast.packT (mq w42 100000000)
def tb42:Nat:=eval% VG.Fast.packT (mb w42 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab42:Payload:=⟨w42,100000000,tq42,tb42,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values43:List Nat:=eval% (List.range 256).map (make32 4 3)
def w43 (i:Nat):=values43.getD i 0
def tq43:Nat:=eval% VG.Fast.packT (mq w43 100000000)
def tb43:Nat:=eval% VG.Fast.packT (mb w43 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab43:Payload:=⟨w43,100000000,tq43,tb43,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values52:List Nat:=eval% (List.range 256).map (make32 5 2)
def w52 (i:Nat):=values52.getD i 0
def tq52:Nat:=eval% VG.Fast.packT (mq w52 100000000)
def tb52:Nat:=eval% VG.Fast.packT (mb w52 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab52:Payload:=⟨w52,100000000,tq52,tb52,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values53:List Nat:=eval% (List.range 256).map (make32 5 3)
def w53 (i:Nat):=values53.getD i 0
def tq53:Nat:=eval% VG.Fast.packT (mq w53 100000000)
def tb53:Nat:=eval% VG.Fast.packT (mb w53 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab53:Payload:=⟨w53,100000000,tq53,tb53,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values63:List Nat:=eval% (List.range 256).map (make32 6 3)
def w63 (i:Nat):=values63.getD i 0
def tq63:Nat:=eval% VG.Fast.packT (mq w63 100000000)
def tb63:Nat:=eval% VG.Fast.packT (mb w63 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab63:Payload:=⟨w63,100000000,tq63,tb63,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values64:List Nat:=eval% (List.range 256).map (make32 6 4)
def w64 (i:Nat):=values64.getD i 0
def tq64:Nat:=eval% VG.Fast.packT (mq w64 100000000)
def tb64:Nat:=eval% VG.Fast.packT (mb w64 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab64:Payload:=⟨w64,100000000,tq64,tb64,by decide +kernel,by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def values74:List Nat:=eval% (List.range 256).map (make32 7 4)
def w74 (i:Nat):=values74.getD i 0
def tq74:Nat:=eval% VG.Fast.packT (mq w74 100000000)
def tb74:Nat:=eval% VG.Fast.packT (mb w74 100000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
def tab74:Payload:=⟨w74,100000000,tq74,tb74,by decide +kernel,by decide +kernel⟩
end SP7.VTable
end
