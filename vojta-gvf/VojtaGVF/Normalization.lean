module

public import VojtaGVF.Window
public import VojtaGVF.JointHeight
public import VojtaGVF.Realization
import all VojtaGVF.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Changing the normalization in §2. Two envelopes give measures on the
same space of ultrafilters. Individual mass and norms can change, even
at points of positive mass. The positive and negative parts of each
common observable define identical Borel measures. This includes the
once-truncated test, for which the gap in the ambient field must also
change.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
open OAI.NumberTheory.Transcendence.Arith

namespace VojtaGVF.Distribution.Layer

variable {ι : Type} {α : ι → Type} {u : Ultrafilter ι} {H : ι → ℝ}
  {b : (Σ i, α i) → ℝ} [MeasurableSpace (Spot u α)]
  (A B : Layer u H b)
local notation "Site" => (Σ i, α i)
local notation "Y" => Spot u α

abbrev part (z : Site) := A.s z / (A.s z + B.s z)

lemma part_range (z : Site) : part A B z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(div_pos (A.pos z) (add_pos (A.pos z) (B.pos z))).le,
    (div_le_one (add_pos (A.pos z) (B.pos z))).mpr (le_add_of_nonneg_right (B.pos z).le)⟩

lemma part_bound : ∀ᶠ i in u, ∀ w, |part A B ⟨i,w⟩| ≤ 1 :=
  .of_forall fun _ _ => by
    rw [abs_of_nonneg (part_range A B _).1]
    exact (part_range A B _).2

/-- The relative contribution of the first scale, allowed to vanish. -/
def share : C(Y,ℝ) := (continuous_limit (A.part_bound B)).choose

lemma share_limit : Limits (part A B) (share A B) :=
  (continuous_limit (A.part_bound B)).choose_spec

lemma share_mem (v : Y) : share A B v ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (share_limit A B v) (.of_forall (part_range A B))

lemma share_add (v : Y) : share A B v + share B A v = 1 := by
  refine tendsto_nhds_unique ((share_limit A B v).add (share_limit B A v))
    (tendsto_const_nhds.congr fun z => ?_)
  rw [part,part,add_comm (B.s _),← add_div,div_self (add_pos (A.pos _) (B.pos _)).ne']

lemma part_mul (z : Site) (t : ℝ) :
    part A B z * (t / A.s z) = part B A z * (t / B.s z) := by
  rw [part,part,add_comm (B.s z)]
  have := A.pos z
  have := B.pos z
  field_simp

/-- The identity also holds where a relative contribution is zero. -/
lemma rescale {d : (Site) → ℝ} {g h : Y → ℝ}
    (ha : Limits (fun z => d z / A.s z) g)
    (hb : Limits (fun z => d z / B.s z) h) (v : Y) :
    share A B v * g v = share B A v * h v := by
  refine tendsto_nhds_unique ((share_limit A B v).mul (ha v))
    (((share_limit B A v).mul (hb v)).congr fun z => ?_)
  exact B.part_mul A z (d z)

variable [BorelSpace (Spot u α)]

/-- Change of measure. Neither of the original measures need dominate
the other. No division by the limiting share is used. -/
theorem measure_change :
    A.μ = (A.μ + B.μ).withDensity (fun v => ENNReal.ofReal (share A B v)) := by
  let a := fun v => ENNReal.ofReal (share A B v)
  let c := fun v => ENNReal.ofReal (share B A v)
  have ha : Measurable a := (share A B).continuous.measurable.ennreal_ofReal
  have he : a + c = 1 := by
    funext v
    rw [Pi.add_apply,Pi.one_apply]
    unfold a c
    rw [← ENNReal.ofReal_add (share_mem A B v).1 (share_mem B A v).1,share_add,
      ENNReal.ofReal_one]
  have hf := A.finite
  have hf' := B.finite
  have hr := A.regular
  have hr' := B.regular
  have hle : B.μ.withDensity a ≤ B.μ := by
    conv_rhs => rw [← withDensity_one (μ := B.μ)]
    exact withDensity_mono (.of_forall fun v => (ENNReal.ofReal_le_ofReal
      (share_mem A B v).2).trans_eq ENNReal.ofReal_one)
  have := regular_of_le hle
  have := isFiniteMeasure_of_le _ hle
  have cross : B.μ.withDensity a = A.μ.withDensity c := by
    let d := fun z => A.s z * B.s z / (A.s z + B.s z)
    have hd₁ : Limits (fun z => d z / A.s z) (share B A) := by
      intro v
      refine (share_limit B A v).congr fun z => ?_
      dsimp only [part,d]
      rw [add_comm (B.s z)]
      have := A.pos z
      field_simp
    have hd₂ : Limits (fun z => d z / B.s z) (share A B) := by
      intro v
      refine (share_limit A B v).congr fun z => ?_
      dsimp only [part,d]
      have := B.pos z
      field_simp
    apply density_ext (g := share B A) (fun v => (share_mem B A v).1)
    intro f k hk
    rw [integral_withDensity_eq_integral_toReal_smul ha (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
    simp only [a, ENNReal.toReal_ofReal (share_mem A B _).1, smul_eq_mul]
    exact tendsto_nhds_unique
      (B.weighted_limit (B.automatic fun v => ⟨_,hd₂ v⟩) hd₂ hk)
      (A.weighted_limit (A.automatic fun v => ⟨_,hd₁ v⟩) hd₁ hk)
  change A.μ = (A.μ + B.μ).withDensity a
  rw [withDensity_add_measure,cross,← withDensity_add_left ha c,he,withDensity_one]

omit [BorelSpace (Spot u α)] in
lemma continuous_of_limits {d : (Site) → ℝ} {g : Y → ℝ}
    (h : Limits (fun z => d z / A.s z) g) : Continuous g := by
  obtain ⟨G,_,hG,_⟩ := A.integral d (A.automatic fun v => ⟨_,h v⟩)
  rw [show g = ⇑G from funext fun v => tendsto_nhds_unique (h v) (hG v)]
  exact G.continuous

/-- The positive part of a test gives a canonical measure on every
Borel subset of the common fibre. Apply this also to −d for its
negative part. Only existence of the two limits is needed. -/
theorem same_measure {d : (Site) → ℝ} {g h : Y → ℝ}
    (ha : Limits (fun z => d z / A.s z) g)
    (hb : Limits (fun z => d z / B.s z) h) :
    A.μ.withDensity (fun v => ENNReal.ofReal (g v)) =
      B.μ.withDensity (fun v => ENNReal.ofReal (h v)) := by
  have e := measure_change B A
  rw [add_comm] at e
  refine (congrArg (fun M : Measure Y => M.withDensity (fun v => ENNReal.ofReal (g v)))
    (measure_change A B)).trans ?_
  refine Eq.trans ?_ (congrArg (fun M : Measure Y =>
    M.withDensity (fun v => ENNReal.ofReal (h v))) e.symm)
  rw [← withDensity_mul _ (share A B).continuous.measurable.ennreal_ofReal
      (A.continuous_of_limits ha).measurable.ennreal_ofReal,
    ← withDensity_mul _ (share B A).continuous.measurable.ennreal_ofReal
      (B.continuous_of_limits hb).measurable.ennreal_ofReal]
  congr 1
  funext v
  rw [Pi.mul_apply,Pi.mul_apply,← ENNReal.ofReal_mul (share_mem A B v).1,
    ← ENNReal.ofReal_mul (share_mem B A v).1,rescale A B ha hb]

end VojtaGVF.Distribution.Layer

namespace VojtaGVF.Adelic.System
open Distribution Layer Joint

variable {ι E E' : Type} {F : ι → Type} [Field E] [Field E']
  [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : E →+* Ultrafield u F} {ψ : E' →+* Ultrafield u F}
  (A : System u H φ) (B : System u H ψ)

/-- The countable fields can be different. It is enough to identify
the representatives of this single element. -/
theorem log_change (v : Fibre u F) {x : E} {y : E'} (h : φ x = ψ y) :
    share A.D B.D v * Real.log (A.abs v x) =
      share B.D A.D v * Real.log (B.abs v y) := by
  rw [A.log_abs,B.log_abs]
  exact Layer.rescale A.D B.D (d := evalLog (φ x).rep)
    (fun w => A.log_limit w (Ultrafield.mk_rep _))
    (fun w => B.log_limit w ((Ultrafield.mk_rep _).trans h)) v

variable [Countable E] [Countable E']

/-- The step sizes transform on the overlap, including infinite steps.
At a vanishing share the product 0 · ∞ need not be continuous. -/
theorem gap_change (v : Fibre u F)
    (ha : 0 < share A.D B.D v ∨ gap A.asLimit v ≠ ∞)
    (hb : 0 < share B.D A.D v ∨ gap B.asLimit v ≠ ∞) :
    ENNReal.ofReal (share A.D B.D v) * gap A.asLimit v =
      ENNReal.ofReal (share B.D A.D v) * gap B.asLimit v := by
  have h₁ := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (share_limit A.D B.D v))
    (ha.imp_left fun h => (ENNReal.ofReal_pos.mpr h).ne')
    (gap_limit A.asLimit v) (.inr ENNReal.ofReal_ne_top)
  have h₂ := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (share_limit B.D A.D v))
    (hb.imp_left fun h => (ENNReal.ofReal_pos.mpr h).ne')
    (gap_limit B.asLimit v) (.inr ENNReal.ofReal_ne_top)
  refine tendsto_nhds_unique h₁ (h₂.congr fun z => ?_)
  change ENNReal.ofReal (part B.D A.D z) * ENNReal.ofReal (ArithmeticJacobian.step z.2 / B.D.s z) =
    ENNReal.ofReal (part A.D B.D z) * ENNReal.ofReal (ArithmeticJacobian.step z.2 / A.D.s z)
  rw [← ENNReal.ofReal_mul (part_range B.D A.D z).1,
    ← ENNReal.ofReal_mul (part_range A.D B.D z).1]
  exact congrArg ENNReal.ofReal (B.D.part_mul A.D z _)

/-- For the truncated test the change of scale is unconditional, even
at the endpoints. In particular the measure agrees on all Borel sets. -/
theorem cutoff_change {c : Site F → ℝ} {g h : Fibre u F → ℝ}
    (ha : Test A.asLimit c g) (hb : Test B.asLimit c h) :
    (∀ v, share A.D B.D v * cutoff (g v) (gap A.asLimit v) =
      share B.D A.D v * cutoff (h v) (gap B.asLimit v)) ∧
    A.D.μ.withDensity (fun v => ENNReal.ofReal (cutoff (g v) (gap A.asLimit v))) =
    B.D.μ.withDensity (fun v => ENNReal.ofReal (cutoff (h v) (gap B.asLimit v))) :=
  ⟨Layer.rescale A.D B.D (d := fun z => once z.2 (c z)) ha.truncated.lim hb.truncated.lim,
    same_measure A.D B.D (d := fun z => once z.2 (c z)) ha.truncated.lim hb.truncated.lim⟩

end VojtaGVF.Adelic.System
