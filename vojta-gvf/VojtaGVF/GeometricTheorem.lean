module

public import VojtaGVF.TheoremA
public import VojtaGVF.MovingHeight
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints

/-!
From the geometric short tangent basis to Theorem A. We use
Proposition 9.1 directly for the countersequence on a resolution.
The proof shares the reduction to projective SNC pairs with the
spectral argument in Atlas, but does not use the Jacobian bound
over fields of bounded degree or the integral formula (9.4).
-/

public section
open Filter Topology AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.LogFibre

/-- The last argument of §9 with the original tangent space and its top
exterior power. The contradiction works also in dimension zero. -/
theorem projective : Model.ProjectiveBound := by
  intro K _ _ Y _ q _ T snc R A b f g wf wg r ε hε
  have := IsProjective.isProper q
  let := q.spFn.toAlgebra
  have : CharZero Y.Fn := charZero_of_injective_ringHom q.spFn.injective
  have := q.essFiniteType_spFn
  have := Algebra.EssFiniteType.comp ℚ K Y.Fn
  have := countableField Y.Fn
  apply Model.bound_of_generic R snc.nc b wg r hε
  intro E _ _ y p H gen deg hH hg
  obtain ⟨Z,hZ,hu⟩ := asymptotic R snc gen deg hH b wg hg wf
  filter_upwards [hu,hZ.eventually_lt_const hε,hH.eventually (eventually_gt_atTop 0)]
    with i hi hi' hp
  exact hi.trans (add_le_add le_rfl ((div_lt_iff₀ hp).mp hi').le)

/-- A second proof at the same interface as the OAI comparator. -/
theorem theoremA : TruncatedHeightInequality :=
  of_algebraic_points (truncatedBound_of_closedPoints (Model.closed projective))

end VojtaGVF.LogFibre
