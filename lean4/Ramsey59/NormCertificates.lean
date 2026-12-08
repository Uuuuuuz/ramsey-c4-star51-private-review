import Lean

/-! Integer certificates for Section 4. Constants are checked, not trusted. -/
namespace Ramsey59

def normTable : Array Nat := #[0, 0, 0, 8, 7, 55, 6, 377, 47, 323, 41, 17711, 46, 121393, 281, 1891, 2207, 5702887, 321, 39088169, 2161, 88831, 13201, 1836311903, 2206, 228841255, 90481, 33385283, 101521, 591286729879, 2521, 4052739537881, 4870847, 196049701, 4250681, 9182179441, 103681, 1304969544928657, 29134601, 9210162781, 4868641, 61305790721611591, 118441, 420196140727489673, 224056801, 10716572161, 1368706081, 19740274219868223167, 4870846, 358890855025747337, 228811001, 20326825084231, 10525900321, 6356306993006846248183, 33385281, 44724928276576801, 10745088481, 954928097357851, 440719107401, 2046711111473984623691759]
def rootTable : Array Nat := #[0, 0, 0, 2, 2, 7, 2, 19, 6, 17, 6, 133, 6, 348, 16, 43, 46, 2388, 17, 6252, 46, 298, 114, 42852, 46, 15127, 300, 5777, 318, 768951, 50, 2013141, 2206, 14001, 2061, 95823, 321, 36124362, 5397, 95969, 2206, 247600062, 344, 648225378, 14968, 103520, 36996, 4443002838, 2206, 599074999, 15126, 4508528, 102595, 79726451024, 5777, 211482690, 103658, 30901910, 663866, 1430633115607]

def normValue (d : Nat) : Nat := normTable[d]!
def rootValue (d : Nat) : Nat := rootTable[d]!

def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n+1 => let (a, b) := fibPair n; (b, a + b)
def fib (n : Nat) : Nat := (fibPair n).1

def productAt (m : Nat) : Nat :=
  (List.range (m+1)).foldl
    (fun acc d => if 3 ≤ d ∧ m % d = 0 then acc * normValue d else acc)
    (if m % 2 = 0 then 3 else 1)

theorem product_table_correct :
    ∀ i : Fin 57, productAt (i.val + 3) = fib (2 * (i.val + 3)) := by
  decide

theorem square_intervals :
    ∀ i : Fin 57, let d := i.val + 3; let k := rootValue d
      k*k < normValue d ∧ normValue d < (k+1)*(k+1) := by
  decide

theorem normValue_not_square (i : Fin 57) (x : Nat) :
    x * x ≠ normValue (i.val + 3) := by
  intro h
  let k := rootValue (i.val + 3)
  have ht : k*k < normValue (i.val + 3) ∧ normValue (i.val + 3) < (k+1)*(k+1) :=
    square_intervals i
  by_cases hk : x ≤ k
  · have hh := Nat.mul_le_mul hk hk
    omega
  · have hk' : k+1 ≤ x := by omega
    have hh := Nat.mul_le_mul hk' hk'
    omega

#print axioms product_table_correct
#print axioms normValue_not_square

end Ramsey59
