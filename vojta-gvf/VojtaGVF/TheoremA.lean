module

public import VojtaGVF.Atlas
public import VojtaGVF.ShortJacobian
public import OAI.NumberTheory.Vojta.Statements
public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedInequality
public import OAI.NumberTheory.Vojta.Geometry.Height.ClosedPointBound
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints
import OAI.NumberTheory.Vojta.Comparison.Variety
import OAI.NumberTheory.Vojta.Comparison.WeilHeight

/-!
The original OAI scheme and height interfaces. The last conversion follows
OAI.NumberTheory.Vojta.Main. The bounded-degree estimate here is obtained
from short vectors in §8, followed by the integral formula in Model.closed.
-/

public section
namespace VojtaGVF

open OAI.NumberTheory.Vojta

section
open Geometry

theorem closedPointBound : ClosedPointTruncatedBound :=
  Model.closed (Model.projective_of_jacobian shortJacobian)

theorem algebraicPointBound : AlgebraicPoint.TruncatedHeightInequality :=
  truncatedBound_of_closedPoints closedPointBound

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Comparison
open scoped Classical

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

/-- The conversion between the established OAI interfaces is independent
of the proof of the projective estimate. -/
theorem of_algebraic_points (bound : Geometry.AlgebraicPoint.TruncatedHeightInequality) :
    TruncatedHeightInequality := by
  intro K _ _ X π _ _ _ D hD A hA b M r hr ε hε
  obtain ⟨L, hL⟩ := isLine_iff_exists_representation.mp hA
  obtain ⟨Z, cl, ne, sub, bound⟩ :=
    bound π _ ((normalCrossings_iff π D).mp hD).1 L
      ((hL.big_iff π).mp b) (model M) r hr ε hε
  refine ⟨Z, cl, ne, sub, fun f g hf hg => ?_⟩
  obtain ⟨c, hc⟩ := bound _ _ ((represents_logCanonicalBundle π hD).weil.mp hf) (hL.weil.mp hg)
  refine ⟨c, fun x P => ?_⟩
  rw [(fieldOfDefinition_subsingleton x).elim P (field x), count_eq]
  exact hc (points x)

/-- Theorem A with precisely the definitions and quantifiers of the OAI
comparator. The proof goes through the completed residue fields above. -/
theorem truncated_height_inequality :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C := by
  exact of_algebraic_points algebraicPointBound

end VojtaGVF
