import Init

namespace Erdos169ProductTail

def endPoint : Nat := 11040072240830367793069862578805295359478306765723915392086705550930021317772587394566209317980690521000387
def capacity : Nat := 3637779048347731684734444344062337339652346794411229357297567995697393595989564413792161697293026
def scale : Nat := 10^44

/-- Depth-first sum over every base-five word using only digits 0 through 3. -/
def treeSum (g : Nat → Nat) : Nat → Nat → Nat
  | 0, q => g q
  | n+1, q => treeSum g n (5*q) + treeSum g n (5*q+1) +
              treeSum g n (5*q+2) + treeSum g n (5*q+3)

def payment (j : Nat) : Nat := if j=0 then 0 else capacity * scale / (endPoint*(2*j+1))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Direct kernel reduction evaluates every rounded-down summand. -/
theorem exact_payment : treeSum payment 8 0 = 98548640302346256053854653524702938 := by
  decide +kernel

#print axioms exact_payment
end Erdos169ProductTail
