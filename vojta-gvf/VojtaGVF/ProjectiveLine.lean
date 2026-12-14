module

public import VojtaGVF.MovingHeight
public import Mathlib.LinearAlgebra.Projectivization.Basic
import all VojtaGVF.Subspace
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
Proposition 7.4 in individual projective fibres. The tautological
line height is the twist height minus the projective height of the
evaluations of the generating forms. A single error term works for
all lines in the fibre, including those chosen after the point.
-/

@[expose] public section
noncomputable section
open Filter Topology Module CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.LogFibre

variable {F K I J L : Type} [Field F] [Field K] [Fintype I] [Fintype J] [Fintype L]
  {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X} {P : X.Line}
  {a : J → X.Raw} {s : I → (logCotangent π D).Raw}
  {t : L → (logCotangent π D).Hom P.toMod} {x : X.pt F} {n : ℕ}

/-- The projective fibre of lines in the logarithmic cotangent space. -/
abbrev CotangentLine (π : X ⟶ Sp K) (D : Set X) {F : Type} [Field F] (x : X.pt F) :=
  Projectivization F (Module.Dual F (Tangent π D x))

variable [NumberField F] [NumberField K]

/-- The tautological subline M₁, with the metric defined by the twist P.
Multiplying a representative q by a scalar leaves this height unchanged. -/
def lineHeight (a : J → X.Raw) (t : L → (logCotangent π D).Hom P.toMod) (x : X.pt F) :
    CotangentLine π D x → ℝ :=
  Projectivization.lift (fun q => projectiveHeight (x.eval ∘ a) -
    projectiveHeight (q.val ∘ formAt t x)) (by
      intro q r d hd
      have hd' : d ≠ 0 := by
        rintro rfl
        exact q.property (hd.trans (zero_smul _ _))
      rw [hd]
      exact congrArg (_ - ·) (projectiveHeight_mul (Set.finite_range (r.val ∘ formAt t x)) hd'))

private lemma peak_mul_left (w : Place F) (d : F) (b : L → F) :
    peak w (fun i => d * b i) = w.abv d * peak w b := by
  apply le_antisymm
  · apply peak_le (mul_nonneg (w.abv.nonneg _) (peak_nonneg ..))
    intro i
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (le_peak w b i) (w.abv.nonneg d)
  obtain ⟨i,hi⟩ := largest_eq (fun i : Option L => i.elim 0 (fun j => w.abv (b j)))
  unfold peak at *
  rw [hi]
  cases i with
  | none => simp only [Option.elim_none,mul_zero]; exact peak_nonneg ..
  | some j =>
    rw [Option.elim_some,← map_mul]
    exact le_peak w (fun i => d * b i) j

/-- Test a primitive representative against the Euler class. This is a
predicate on projective points, independent of the scalar as well. -/
def lineDetects (R : ReductionModel π) (D : Set X) (a : J → X.Raw)
    (s : I → (logCotangent π D).Raw) (t : L → (logCotangent π D).Hom P.toMod)
    (U : Cover π D n) (x : X.pt F) (w : FinPlace F) : CotangentLine π D x → Prop :=
  Projectivization.lift (fun q => R.contact D x w ∧ ∃ θ, EulerLift R D a s U x w θ ∧
    w.abv (q.val θ) = peak w.place (q.val ∘ formAt t x) / peak w.place (x.eval ∘ a)) (by
      intro q r d hd
      have hd' : d ≠ 0 := by
        rintro rfl
        exact q.property (hd.trans (zero_smul _ _))
      refine propext (and_congr_right fun _ => exists_congr fun θ => and_congr_right fun _ => ?_)
      rw [hd]
      change w.abv (d * r.val θ) =
        peak w.place (fun j => d * (r.val ∘ formAt t x) j) / _ ↔ _
      rw [map_mul,peak_mul_left,mul_div_assoc]
      exact mul_right_inj' (w.abv.pos hd').ne')

def oneAlt (q : Module.Dual F (Tangent π D x)) :
    Tangent π D x [⋀^Fin 1]→ₗ[F] F :=
  AlternatingMap.ofSubsingleton F _ F (0 : Fin 1) q

omit [NumberField F] [NumberField K] in
private lemma oneAlt_ne {q : Module.Dual F (Tangent π D x)} (hq : q ≠ 0) :
    oneAlt q ≠ 0 := by
  intro he
  refine hq (LinearMap.ext fun z => ?_)
  change oneAlt q (fun _ => z) = 0
  rw [he,AlternatingMap.zero_apply]

lemma lineDetects_mk (R : ReductionModel π) (U : Cover π D n) (w : FinPlace F)
    (q : Module.Dual F (Tangent π D x)) (hq : q ≠ 0) :
    lineDetects R D a s t U x w (Projectivization.mk F q hq) ↔
      Detects R D a s t U x w (oneAlt q) := by
  rw [lineDetects,Projectivization.lift_mk,Detects]
  refine and_congr_right fun _ => exists_congr fun θ => and_congr_right fun he => ?_
  rw [visible_line he.2.1,exteriorNorm,wedgeNorm,pow_one]
  suffices hp : peak w.place (q ∘ formAt t x) =
      peak w.place (fun j => oneAlt q (formAt t x ∘ j)) by
    change w.abv (q θ) = peak w.place (q ∘ formAt t x) / _ ↔ _
    rw [hp]
    rfl
  apply le_antisymm
  · apply peak_le (peak_nonneg ..)
    exact fun i => le_peak w.place (fun j => oneAlt q (formAt t x ∘ j)) (fun _ => i)
  · apply peak_le (peak_nonneg ..)
    exact fun i => le_peak w.place (q ∘ formAt t x) (i 0)

variable [IsIntegral X] [IsProper π] (snc : SNC π D)
  (ha : P.Generates a) (hs : System (logCotangent π D) P s)
  (ht : ∀ z, Submodule.span (X.Os z) (Set.range (forms t z)) = ⊤)

include snc ha hs ht in
lemma lineHeight_mk (q : Module.Dual F (Tangent π D x)) (hq : q ≠ 0) :
    lineHeight a t x (Projectivization.mk F q hq) =
      -(∑ᶠ v, v.weight * Real.log (exteriorNorm a t x v (oneAlt q))) := by
  have := snc.smooth
  obtain ⟨d,hd⟩ := constRdim π
  obtain ⟨C,hC⟩ := operator_bound π 1 (logCotangent.vb snc hd) ha hs ht
  obtain ⟨u,hu⟩ := Function.ne_iff.mp (show (⇑q) ≠ (0 : Tangent π D x → F) from
    fun he => hq (LinearMap.ext (congrFun he)))
  let v : Place F := .inf Classical.ofNonempty
  have hn : oneAlt q (fun _ => u) ≠ 0 := hu
  have hr := inputs_ne (positive hn (hC x v (oneAlt q) _))
  have he : Set.range (fun j => oneAlt q (formAt t x ∘ j)) = Set.range (q ∘ formAt t x) := by
    exact Set.ext fun _ => ⟨fun ⟨j,hj⟩ => ⟨j 0,hj⟩,fun ⟨j,hj⟩ => ⟨fun _ => j,hj⟩⟩
  unfold exteriorNorm
  rw [sum_wedge 1 (a := x.eval ∘ a) (generators_ne ha x) hr,projectiveHeight_congr he,Nat.cast_one,one_mul,neg_sub]
  rfl

include snc ha hs ht in
/-- Proposition 7.4 for all rational lines simultaneously. There is
no height bound on the lines and no genericity condition on their lifts. -/
theorem rational_lines (R : ReductionModel π) {ι : Type} {u : Ultrafilter ι}
    {x : ι → X.pt ℚ} (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    {H : ι → ℝ} (hh : Tendsto H u atTop) {B : X.Line} (hB : Big B)
    {g : X → ℝ} (wg : IsWeil B g) (hg : ∃ c : ℝ, ∀ᶠ i in u, g (x i).support ≤ c * H i)
    (N : ℕ) :
    ∃ (n : ℕ) (U : Cover π D n) (Z : ι → ℝ), Tendsto (fun i => Z i / H i) u (𝓝 0) ∧
      ∀ᶠ i in u, ∀ p : CotangentLine π D (x i),
        lineHeight a t (x i) p ≤
          detectedCount N (fun w => lineDetects R D a s t U (x i) w p) + Z i := by
  obtain ⟨n,U,Z,hZ,hm⟩ := moving hx (r := 1) (by simp) snc R ha hs ht hh hB wg hg 1 N
  refine ⟨n,U,Z,hZ,?_⟩
  filter_upwards [hm] with i hi p
  rw [← p.mk_rep, lineHeight_mk snc ha hs ht]
  simp_rw [lineDetects_mk]
  simpa only [NumberField.discr_rat,Int.cast_one,abs_one,Real.log_one,zero_div,zero_add] using
    hi _ (oneAlt_ne p.rep_nonzero)

section Tautological
open Subbundle
variable {Y : Scheme.{0}} [IsIntegral Y] {W : ModSh.{0,0,0} Y.𝒪}

include snc ha hs ht in
/-- Identification with an ordinary Weil height. Take a proper parameter
space carrying a rank-one subbundle W. At each lift and for every Plücker
generator, the induced projective point has the height of det W up to a
constant uniform over points, lifts, generators and fields. -/
theorem tautological (f : Y ⟶ X) [IsProper f]
    (φ : W.Hom (f.map𝒪.pullMod (logCotangent π D))) (hp : Split f φ)
    (h : W.VBOfRank 1) {g : Y → ℝ} (wg : IsWeil W.detLine g) :
    ∃ C : ℝ, ∀ {E : Type} [Field E] [NumberField E] (y : Y.pt E)
        (q : DualFibre W y [⋀^Fin 1]→ₗ[E] E), q ≠ 0 →
      ∃ (v : Module.Dual E (Tangent π D (f.pt y))) (hv : v ≠ 0),
        oneAlt v = q.compLinearMap (project f φ y) ∧
        |g y.support - lineHeight a t (f.pt y) (Projectivization.mk E v hv)| ≤ C := by
  have := snc.smooth
  obtain ⟨d,hd⟩ := constRdim π
  have ht' := restrict_span f φ (logCotangent.vb snc hd) hp ht
  obtain ⟨C,hC⟩ := determinant_height h _ (f ≫ π) wg (ha.pull f) ht'
  refine ⟨C,?_⟩
  intro E _ _ y q hq
  obtain ⟨v,hv⟩ := (AlternatingMap.ofSubsingleton E (Tangent π D (f.pt y)) E (0 : Fin 1)).surjective
    (q.compLinearMap (project f φ y))
  change oneAlt v = _ at hv
  have hn : v ≠ 0 := by
    rintro rfl
    exact plucker_ne f φ y h ht' hq (hv.symm.trans (AlternatingMap.ext fun _ => rfl))
  refine ⟨v,hn,hv,?_⟩
  rw [lineHeight_mk snc ha hs ht,hv]
  simp_rw [norm_eq f φ y]
  exact hC y q hq

end Tautological

end VojtaGVF.LogFibre
