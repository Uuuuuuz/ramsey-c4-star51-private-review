import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.Linarith

/-! The two-walk counting argument of Section 3. -/
namespace Ramsey59

open Finset

/-- Distinct vertices have at most one common neighbor. -/
def UniqueCommon (G : SimpleGraph (Fin 59)) : Prop :=
  ∀ ⦃v w u t : Fin 59⦄, v ≠ w →
    G.Adj v u → G.Adj w u → G.Adj v t → G.Adj w t → u = t

theorem force_regular (G : SimpleGraph (Fin 59)) [DecidableRel G.Adj]
    (hcode : UniqueCommon G) (hmin : ∀ v, 8 ≤ G.degree v) :
    ∀ v, G.degree v = 8 := by
  intro v
  let S := G.neighborFinset v
  let T := fun u => (G.neighborFinset u).erase v
  have hdis : (S : Set (Fin 59)).PairwiseDisjoint T := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    have hivi : G.Adj v i := (G.mem_neighborFinset v i).mp hi
    have hvj : G.Adj v j := (G.mem_neighborFinset v j).mp hj
    have hwi' := Finset.mem_erase.mp hwi
    have hwj' := Finset.mem_erase.mp hwj
    have hwiA := (G.mem_neighborFinset i w).mp hwi'.2
    have hwjA := (G.mem_neighborFinset j w).mp hwj'.2
    exact hij (hcode hwi'.1.symm hivi hwiA.symm hvj hwjA.symm)
  have hsubset : S.biUnion T ⊆ (Finset.univ : Finset (Fin 59)).erase v := by
    intro x hx
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, Finset.mem_univ x⟩
  have hbound : (S.biUnion T).card ≤ 58 := by
    simpa using Finset.card_le_card hsubset
  have h7 : ∀ u ∈ S, 7 ≤ (T u).card := by
    intro u hu
    have hv : v ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
    dsimp [T]
    rw [Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree]
    have := hmin u
    omega
  have hcount : 7 * S.card ≤ (S.biUnion T).card := by
    rw [Finset.card_biUnion hdis]
    calc
      7 * S.card = ∑ _u ∈ S, (7 : Nat) := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ S, (T u).card := Finset.sum_le_sum h7
  change 7 * G.degree v ≤ (S.biUnion T).card at hcount
  have := hmin v
  omega

/-- The auxiliary matrix records non-diagonal pairs of codegree zero. -/
def missingMatrix (G : SimpleGraph (Fin 59)) [DecidableRel G.Adj] :
    Matrix (Fin 59) (Fin 59) ℚ :=
  fun v w => if v ≠ w ∧ ((G.neighborFinset v).filter (G.Adj w)).card = 0 then 1 else 0

theorem square_add_missing (G : SimpleGraph (Fin 59)) [DecidableRel G.Adj]
    (hcode : UniqueCommon G) (hmin : ∀ v, 8 ≤ G.degree v) :
    G.adjMatrix ℚ * G.adjMatrix ℚ + missingMatrix G =
      Matrix.of (fun _ _ => (1 : ℚ)) + (7 : ℚ) • (1 : Matrix (Fin 59) (Fin 59) ℚ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [missingMatrix, G.adjMatrix_mul_self_apply_self, force_regular G hcode hmin i]
    norm_num
  · let T := (G.neighborFinset i).filter (G.Adj j)
    have hT : T.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      exact hcode h ((G.mem_neighborFinset i a).mp ha'.1) ha'.2
        ((G.mem_neighborFinset i b).mp hb'.1) hb'.2
    have hcount : (G.adjMatrix ℚ * G.adjMatrix ℚ) i j = (T.card : ℚ) := by
      rw [G.adjMatrix_mul_apply]
      simp only [G.adjMatrix_apply]
      change (∑ u ∈ G.neighborFinset i, if G.Adj u j then (1 : ℚ) else 0) = (T.card : ℚ)
      calc
        _ = ∑ u ∈ G.neighborFinset i, if G.Adj j u then (1 : ℚ) else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : G.Adj u j
          · simp [hu, hu.symm]
          · have hn : ¬ G.Adj j u := fun hv => hu hv.symm
            simp [hu, hn]
        _ = _ := by rw [← Finset.sum_filter]; simp [T]
    have ht : T.card = 0 ∨ T.card = 1 := by omega
    change (G.adjMatrix ℚ * G.adjMatrix ℚ) i j + missingMatrix G i j =
      (1 : ℚ) + 7 * (1 : Matrix (Fin 59) (Fin 59) ℚ) i j
    rw [hcount]
    rcases ht with ht | ht
    · simp [missingMatrix, show ((G.neighborFinset i).filter (G.Adj j)).card = T.card from rfl,
        ht, h]
    · simp [missingMatrix, show ((G.neighborFinset i).filter (G.Adj j)).card = T.card from rfl,
        ht, h]

open scoped Matrix in
theorem missing_row_sum (G : SimpleGraph (Fin 59)) [DecidableRel G.Adj]
    (hcode : UniqueCommon G) (hmin : ∀ v, 8 ≤ G.degree v)
    (i : Fin 59) : ∑ j : Fin 59, missingMatrix G i j = 2 := by
  let A := G.adjMatrix ℚ
  let one : Fin 59 → ℚ := Function.const _ 1
  have hA (q : ℚ) : A *ᵥ Function.const _ q = Function.const _ (8 * q) := by
    funext j
    simp [A, G.adjMatrix_mulVec_const_apply, force_regular G hcode hmin j]
  have hAA : (A * A) *ᵥ one = Function.const _ (8 * (8 * 1)) := by
    rw [← Matrix.mulVec_mulVec]
    change A *ᵥ (A *ᵥ Function.const _ 1) = _
    rw [hA, hA]
  have h := congrArg (fun M : Matrix (Fin 59) (Fin 59) ℚ => (M *ᵥ one) i)
    (square_add_missing G hcode hmin)
  change (((A * A + missingMatrix G) *ᵥ one) i) = _ at h
  rw [Matrix.add_mulVec, Pi.add_apply, hAA, Matrix.add_mulVec, Pi.add_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h
  simp [Matrix.mulVec, dotProduct, one] at h
  linarith

#print axioms force_regular
#print axioms square_add_missing
#print axioms missing_row_sum

end Ramsey59
