import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Data.Rat.Lemmas

/-! The field-norm argument in Section 4, abstracted from the cyclotomic
identification. If f is the monic minimal polynomial of γ = 7 − β, then
the signed constant coefficient is the field norm of γ. -/
namespace Ramsey59
open Polynomial IntermediateField

theorem irreducible_comp_sq_of_norm (f : ℚ[X]) (hm : f.Monic) (hf : Irreducible f)
    (hn : ¬ IsSquare ((-1 : ℚ)^f.natDegree * f.coeff 0)) :
    Irreducible (f.comp (X^2)) := by
  apply Polynomial.irreducible_comp hm (monic_X_pow 2) hf
  intro E _ _ x hx
  have hxi : IsIntegral ℚ x := minpoly.ne_zero_iff.mp (by rw [hx]; exact hf.ne_zero)
  let pb := adjoin.powerBasis hxi
  have hnorm : Algebra.norm ℚ (AdjoinSimple.gen ℚ x) =
      (-1 : ℚ)^f.natDegree * f.coeff 0 := by
    calc
      _ = Algebra.norm ℚ pb.gen := by rw [adjoin.powerBasis_gen]
      _ = (-1 : ℚ)^pb.dim * (minpoly ℚ pb.gen).coeff 0 :=
        Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
      _ = _ := by rw [adjoin.powerBasis_dim, adjoin.powerBasis_gen, minpoly_gen, hx]
  rw [Polynomial.map_pow, Polynomial.map_X, X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
  intro a ha
  apply hn
  refine ⟨Algebra.norm ℚ a, ?_⟩
  rw [← hnorm, ← ha, map_pow, pow_two]

#print axioms irreducible_comp_sq_of_norm

end Ramsey59
