import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Abel

/-! The determinant identity relating p(X)p(−X) to the square of a matrix. -/
namespace Ramsey59
open Polynomial Matrix

theorem charpoly_square_expand {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    expand R 2 (A*A).charpoly = A.charpoly * (-A).charpoly := by
  simp only [Matrix.charpoly, (expand R 2).map_det, ← Matrix.det_mul]
  change _ = (A.charmatrix * (-A).charmatrix).det
  congr 1
  let Y := Matrix.scalar n (X : R[X])
  let K := (C : R →+* R[X]).mapMatrix A
  have hcomm : Y * K = K * Y := (Matrix.scalar_commute _ (Commute.all _) _).eq
  have hc : (C : R →+* R[X]).mapMatrix (A*A) = K*K := map_mul _ _ _
  have hy : Matrix.scalar n ((X : R[X]) ^ 2) = Y*Y := by simp only [Y, pow_two, map_mul]
  have hex : (expand R 2).toRingHom.mapMatrix (A*A).charmatrix = Y*Y - K*K := by
    rw [← hc, ← hy]
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [expand_X]
      exact congrArg (fun M : Matrix n n R[X] => M i i) hc
    · simp [h, Matrix.charmatrix_apply_ne]
      exact congrArg (fun M : Matrix n n R[X] => M i j) hc
  change (expand R 2).toRingHom.mapMatrix (A*A).charmatrix = _
  rw [hex]
  change Y*Y - K*K = (Y - K) * (Y - (C : R →+* R[X]).mapMatrix (-A))
  rw [map_neg, sub_neg_eq_add]
  change Y*Y - K*K = (Y - K) * (Y + K)
  simp only [sub_mul, mul_add, hcomm]
  abel

#print axioms charpoly_square_expand

end Ramsey59
