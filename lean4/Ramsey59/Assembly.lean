import Ramsey59.UpperCounting
import Ramsey59.TraceObstruction

namespace Ramsey59

open Polynomial

/-! This is the interface for the remaining spectral proof. The hypothesis
is precisely the claimed shape of the characteristic polynomial in (8).
It is a normal Lean hypothesis, not a declared axiom. -/
theorem no_59_graph_of_factorization
    (spectral : ∀ (G : SimpleGraph (Fin 59)) [DecidableRel G.Adj],
      UniqueCommon G → (∀ v, G.degree v = 8) →
      ∃ (r s : ℕ) (q : ℚ[X]), q.Monic ∧
        (G.adjMatrix ℚ).charpoly = (X - C 8) * (X - C 3)^r *
          (X - C (-3))^s * expand ℚ 2 q)
    (G : SimpleGraph (Fin 59)) [DecidableRel G.Adj]
    (hcode : UniqueCommon G) (hmin : ∀ v, 8 ≤ G.degree v) : False := by
  obtain ⟨r, s, q, hq, hfact⟩ := spectral G hcode (force_regular G hcode hmin)
  exact trace_obstruction_even _ (G.trace_adjMatrix ℚ) r s q hq hfact

#print axioms no_59_graph_of_factorization

end Ramsey59
