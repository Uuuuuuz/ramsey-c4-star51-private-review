import Ramsey59.NormCertificates
import Ramsey59.NormObstruction

/-! Connect the checked integer table with the abstract field-norm test.
The signed constant coefficient identification is intentionally an explicit
input, not an axiom or a proved cyclotomic assertion. -/
namespace Ramsey59
open Polynomial

theorem normValue_rat_not_square (i : Fin 57) :
    ¬ IsSquare (normValue (i.val + 3) : ℚ) := by
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨x, hx⟩
  exact normValue_not_square i x hx.symm

theorem irreducible_of_signed_coefficient (i : Fin 57)
    (f : ℚ[X]) (hm : f.Monic) (hi : Irreducible f)
    (hcoeff : (-1 : ℚ)^f.natDegree * f.coeff 0 = (normValue (i.val+3) : ℚ)) :
    Irreducible (f.comp (X^2)) := by
  apply irreducible_comp_sq_of_norm f hm hi
  rw [hcoeff]
  exact normValue_rat_not_square i

#print axioms irreducible_of_signed_coefficient

end Ramsey59
