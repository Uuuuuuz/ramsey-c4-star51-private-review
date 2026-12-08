import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Linarith

/-! The final trace contradiction of Section 5, conditional on the
factorization obtained in Equation (8). -/
namespace Ramsey59
open Polynomial

theorem trace_obstruction (A : Matrix (Fin 59) (Fin 59) ℚ)
    (htrace : A.trace = 0)
    (r s : ℕ) (evenPart : ℚ[X])
    (hevenMonic : evenPart.Monic) (hevenNext : evenPart.nextCoeff = 0)
    (hchar : A.charpoly =
      (X - C 8) * (X - C 3)^r * (X - C (-3))^s * evenPart) :
    False := by
  have h8 : (X - C (8 : ℚ)).Monic := monic_X_sub_C _
  have h3 : (X - C (3 : ℚ)).Monic := monic_X_sub_C _
  have hn3 : (X - C (-3 : ℚ)).Monic := monic_X_sub_C _
  have ht := Matrix.trace_eq_neg_charpoly_nextCoeff A
  rw [htrace, hchar,
    Monic.nextCoeff_mul ((h8.mul (h3.pow r)).mul (hn3.pow s)) hevenMonic,
    Monic.nextCoeff_mul (h8.mul (h3.pow r)) (hn3.pow s),
    Monic.nextCoeff_mul h8 (h3.pow r),
    Monic.nextCoeff_pow h3, Monic.nextCoeff_pow hn3, hevenNext] at ht
  simp only [nextCoeff_X_sub_C, nsmul_eq_mul, neg_neg, add_zero] at ht
  have hq : (8 : ℚ) = 3 * ((s : ℚ) - (r : ℚ)) := by linarith
  have hz : (8 : ℤ) = 3 * ((s : ℤ) - (r : ℤ)) := by exact_mod_cast hq
  omega

/-- In Equation (8), the even part is a polynomial in X². -/
theorem nextCoeff_expand_two (q : ℚ[X]) : (expand ℚ 2 q).nextCoeff = 0 := by
  by_cases h : q.natDegree = 0
  · simp [nextCoeff, natDegree_expand, h]
  · have hp : ¬ 2 ∣ q.natDegree * 2 - 1 := by omega
    simp [nextCoeff, natDegree_expand, h, coeff_expand (by decide : 0 < 2), hp]

theorem trace_obstruction_even (A : Matrix (Fin 59) (Fin 59) ℚ)
    (htrace : A.trace = 0) (r s : ℕ) (q : ℚ[X]) (hq : q.Monic)
    (hchar : A.charpoly = (X - C 8) * (X - C 3)^r *
      (X - C (-3))^s * expand ℚ 2 q) : False :=
  trace_obstruction A htrace r s _ (hq.expand (by decide)) (nextCoeff_expand_two q) hchar

#print axioms trace_obstruction_even

end Ramsey59
