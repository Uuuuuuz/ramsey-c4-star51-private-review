import Lean

/-! Explicit lower-bound graph. The row masks come from the 58-vertex witness
in the public c4-star-ramsey companion repository (lower_bound_58.json).
The original vertex labels are 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62 in increasing order.
Bit j of row i means that i and j are adjacent. -/
namespace Ramsey59

def lowerRows : Array Nat := #[4538922520609024, 72622751672176656, 144119603437510688, 1134730630152256, 9077845041086978, 18155690048750596, 36311371541121032, 32512, 145242196101169281, 18014707755778192, 9290877818175648, 36169689193251008, 563500817580162, 4582764599312516, 72097178606108808, 17523466567680, 36028868154885121, 72128065894875424, 4785151914541632, 19140367202983938, 35270288478212, 144678211052126216, 2234207627640832, 18034206934303233, 36055189594046736, 9029189495820352, 144132952061118466, 72076287077785604, 17875788170248, 285978576338026496, 2533859040169985, 2323285249441808, 2814887224935456, 2396935617249538, 3379900900706308, 2260597047689736, 4161536, 74771152799745, 144150922472227344, 37154972877492256, 18577350744637760, 72347882295952386, 9007345317232644, 4646570515537928, 532676608, 72198606409449473, 281614567481360, 18058387568724000, 144187756921488448, 4504703440261122, 9007766195142920, 68182605824, 9578945838325761, 5633898151150608, 141837545767456, 72058144347457600, 36066181085544450, 281750460694788]
def lowerAdj (i j : Fin 58) : Bool := Nat.testBit lowerRows[i.val]! j.val
def vertices : List (Fin 58) := List.finRange 58

def degree (A : Fin 58 → Fin 58 → Bool) (i : Fin 58) : Nat :=
  vertices.countP (fun j => A i j)

def common (A : Fin 58 → Fin 58 → Bool) (i j : Fin 58) : Nat :=
  vertices.countP (fun k => A i k && A j k)

set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem lower_symm : ∀ i j, lowerAdj i j = lowerAdj j i := by decide
theorem lower_loopless : ∀ i, lowerAdj i i = false := by decide
theorem lower_min_degree : ∀ i, 7 ≤ degree lowerAdj i := by decide

theorem lower_codegree : ∀ i j, i ≠ j → common lowerAdj i j ≤ 1 := by decide

theorem lower_witness :
    ∃ A : Fin 58 → Fin 58 → Bool,
      (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
      (∀ i, 7 ≤ degree A i) ∧ (∀ i j, i ≠ j → common A i j ≤ 1) :=
  ⟨lowerAdj, lower_symm, lower_loopless, lower_min_degree, lower_codegree⟩

/-- The certificate rules out a four-cycle, whether or not it is induced. -/
theorem lower_no_four_cycle (a b c d : Fin 58) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : lowerAdj a b = true) (hbc : lowerAdj b c = true)
    (hcd : lowerAdj c d = true) (hda : lowerAdj d a = true) : False := by
  let L := vertices.filter (fun k => lowerAdj a k && lowerAdj c k)
  have hb : b ∈ L := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange b, ?_⟩
    rw [hab, lower_symm c b, hbc]
    rfl
  have hd : d ∈ L := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange d, ?_⟩
    rw [lower_symm a d, hda, hcd]
    rfl
  have hlen : L.length ≤ 1 := by
    simpa only [L, common, List.countP_eq_length_filter] using lower_codegree a c hac
  have hp : 0 < L.length := List.length_pos_iff_exists_mem.mpr ⟨b, hb⟩
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp (show L.length = 1 by omega)
  rw [hw] at hb hd
  simp only [List.mem_singleton] at hb hd
  exact hbd (hb.trans hd.symm)

/-- No vertex of the complement can be the center of a star with 51 leaves. -/
theorem lower_complement_max_degree :
    ∀ i : Fin 58, vertices.countP (fun j => i != j && !lowerAdj i j) ≤ 50 := by decide

#print axioms lower_witness
#print axioms lower_no_four_cycle
#print axioms lower_complement_max_degree

end Ramsey59
