module

public import VojtaGVF.Adelic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Field.Ultra

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

section Realization
open scoped ENNReal
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
namespace VojtaGVF.Adelic
open Distribution

variable {ι E J : Type} {F : ι → Type} [Field E]
  [∀ i, Field (F i)] [∀ i, NumberField (F i)] {u : Ultrafilter ι}
  {H : ι → ℝ} {φ : E →+* Ultrafield u F} (hh : Tendsto H u atTop)

namespace System
variable (A : System u H φ)

theorem nonempty_site (u : Ultrafilter ι) (F : ι → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] : Nonempty (Site F) := by
  obtain ⟨i,_⟩ := Ultrafilter.nonempty_of_mem (show Set.univ ∈ u from univ_mem)
  exact ⟨⟨i, .inf (Classical.arbitrary _)⟩⟩

open scoped Bounded in
/-- Completeness for the actual product of scaled completions, with
its uniform norm, as opposed to the topology of pointwise convergence. -/
theorem complete :
    letI := nonempty_site u F
    CompleteSpace (bounded A.components) := by
  let := nonempty_site u F
  exact Bounded.complete (fun z : Site F => (Places.scaled z.2 (A.D.pos z)).Completion)

/-- Identify the space carrying the measure with the fibre in the spectrum
of the product. The projection is induced by the stage index. -/
def spectrumFibre : Fibre u F ≃ₜ
    {p : Bounded.Spectrum A.components //
      ((Bounded.spectrumHomeomorph A.components).symm p).map Sigma.fst = u} :=
  (Bounded.spectrumHomeomorph A.components).subtype (fun _ => by
    rw [Homeomorph.symm_apply_apply])

/-- All small elements of this countable field are simultaneously units
almost everywhere. No intersection over an uncountable small field. -/
theorem units [Countable E] :
    ∀ᵐ v ∂A.D.μ, ∀ x : E, x ≠ 0 → φ x ∈ Sequences.small A.growth → A.abs v x = 1 := by
  refine ae_all_iff.mpr fun x => ?_
  by_cases h : x ≠ 0 ∧ φ x ∈ Sequences.small A.growth
  · have he : ∀ᵐ v ∂A.D.μ, A.abs v x = 1 :=
      Joint.smallUnit A.asLimit (Ultrafield.mk_rep _) h.1 h.2
    exact he.mono (fun _ hv _ _ => hv)
  exact .of_forall (fun _ hx hm => (h ⟨hx,hm⟩).elim)

end System

/-- Joint realization, including the exact tuple height of the GVF from §1.
Every preset test is integrated on the very same fibre. -/
theorem jointSpace [Countable E] [Countable J] (e : E →+* Global.L F hh)
    (f : J → Site F → ℝ) (hf : ∀ j, Budget u H weight (f j)) :
    ∃ A : System u H ((Ultrafield.bddHeight hh).subtype.comp e),
      (∀ (B : Type) [Fintype B] (x : B → E), x ≠ 0 →
        Global.h hh (e ∘ x) = ↑(∫ v, logMax (A.abs v) x ∂A.D.μ)) ∧
      (∀ a, (∫ v, Real.log (A.abs v a) ∂A.D.μ) = 0) ∧
      (∀ j, ∃ g : C(Fibre u F, ℝ), Integrable g A.D.μ ∧
        Limits (fun z => f j z / A.D.s z) g ∧
        Tendsto (fun i => (∑' w, w.weight * f j ⟨i,w⟩) / H i) u (𝓝 (∫ v, g v ∂A.D.μ))) := by
  obtain ⟨A,ctrl⟩ := construct hh ((Ultrafield.bddHeight hh).subtype.comp e)
    (fun x => Ultrafield.mem_bddHeight.mp (e x).property) f hf
  refine ⟨A,?_,fun a => A.gvf.prod_eq a,fun j => A.D.integral _ (ctrl j)⟩
  intro B _ x hx
  have hn : e ∘ x ≠ 0 := fun he => hx (funext (fun i => (map_eq_zero e).mp (congrFun he i)))
  rw [Global.of_ne hh hn]
  exact congrArg (fun z : ℝ => (z : WithBot ℝ))
    (tendsto_nhds_unique (Global.raw_limit hh (e ∘ x))
      (A.heights hx (X := fun j => (e (x j)).val.rep) (fun j => Ultrafield.mk_rep _)).2)

end VojtaGVF.Adelic

end Realization

section Automatic
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
namespace VojtaGVF.Distribution
variable {ι : Type} {α : ι → Type} {u : Ultrafilter ι} {H : ι → ℝ}

/-- A finite bound is automatic if it holds (with possibly different
constants) at every point above u. This uses the full fibre. -/
theorem uniform_bound {f : (Σ i, α i) → ℝ}
    (h : ∀ v : Spot u α, ∃ C, ∀ᶠ z in v.val, f z ≤ C) :
    ∃ C : ℝ, ∀ᶠ i in u, ∀ w, f ⟨i,w⟩ ≤ C := by
  by_contra bad
  let q := comap Sigma.fst (u : Filter ι) ⊓ comap f atTop
  have hq : q.NeBot := by
    apply inf_neBot_iff.mpr
    intro s hs t ht
    obtain ⟨a,ha,hs⟩ := mem_comap.mp hs
    obtain ⟨b,hb,ht⟩ := mem_comap.mp ht
    obtain ⟨C,hC⟩ := mem_atTop_sets.mp hb
    by_contra hn
    refine bad ⟨C,?_⟩
    filter_upwards [ha] with i hi w
    exact le_of_not_gt fun hh => hn ⟨⟨i,w⟩,hs hi,ht (hC _ hh.le)⟩
  let v : Spot u α := ⟨Ultrafilter.of q,Ultrafilter.eq_of_le
    (map_le_iff_le_comap.mpr ((Ultrafilter.of_le q).trans inf_le_left))⟩
  have ht : Tendsto f v.val atTop :=
    tendsto_iff_comap.mpr ((Ultrafilter.of_le q).trans inf_le_right)
  obtain ⟨C,hC⟩ := h v
  obtain ⟨z,hz,hn⟩ := (hC.and (ht.eventually (eventually_gt_atTop C))).exists
  exact hz.not_gt hn

variable {b : (Σ i, α i) → ℝ} [MeasurableSpace (Spot u α)] (D : Layer u H b)

theorem Layer.automatic {d : (Σ i, α i) → ℝ}
    (h : ∀ v : Spot u α, ∃ a, Tendsto (fun z => d z / D.s z) v.val (𝓝 a)) :
    Controlled u D.s d := by
  obtain ⟨C,hC⟩ := uniform_bound (u := u) (f := fun z => |d z / D.s z|) fun v => by
    obtain ⟨a,ha⟩ := h v
    exact ⟨|a|+1,ha.abs.eventually (ge_mem_nhds (lt_add_one _))⟩
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [hC] with i hi w
  have hw := (hi w).trans (le_abs_self C)
  rw [abs_div,abs_of_pos (D.pos _)] at hw
  exact (div_le_iff₀ (D.pos _)).mp hw

/-- In particular no a priori bound on the moving sum is required. -/
theorem Layer.realize {d : (Σ i, α i) → ℝ}
    (hf : ∀ᶠ i in u, Function.HasFiniteSupport (fun w => d ⟨i,w⟩))
    (h : ∀ v : Spot u α, ∃ a, Tendsto (fun z => d z / D.s z) v.val (𝓝 a)) :
    ∃ g : C(Spot u α,ℝ), Integrable g D.μ ∧ Limits (fun z => d z / D.s z) g ∧
      Tendsto (fun i => (∑ᶠ w, b ⟨i,w⟩ * d ⟨i,w⟩) / H i) u (𝓝 (∫ v, g v ∂D.μ)) := by
  obtain ⟨g,hi,hg,ht⟩ := D.integral d (D.automatic h)
  refine ⟨g,hi,hg,ht.congr' ?_⟩
  filter_upwards [hf] with i hs
  exact congrArg (· / H i) (tsum_eq_finsum (hs.mul_right _))

end VojtaGVF.Distribution

end Automatic

section Extension
namespace VojtaGVF.Adelic
open Distribution

variable {ι E K : Type} {F : ι → Type} [Field E] [Field K]
  [∀ i, Field (F i)] [∀ i, CharZero (F i)] {u : Ultrafilter ι} {H : ι → ℝ}

abbrev Rational (ι : Type) := fun _ : ι => ℚ
local notation "Z" => Site (Rational ι)
local notation "V" => Fibre u (Rational ι)
variable {φ : E →+* Ultrafield u (Rational ι)} (A : System u H φ)

/-- Every extension of a finite absolute value is nonarchimedean.
The normed field structure is local to this proof. -/
lemma nonarch_of_nat {L : Type} [Field L] (w : AbsoluteValue L ℝ)
    (h : ∀ n : ℕ, w n ≤ 1) : IsNonarchimedean w := by
  let := w.toNormedField
  have : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one h
  exact fun x y => IsUltrametricDist.norm_add_le_max x y

variable [Algebra E K]

/-- Specialization in an extension. The absolute value above each
rational place may be chosen independently at every stage. -/
structure Extension (φ : E →+* Ultrafield u (Rational ι)) (K : Type) [Field K] [Algebra E K]
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, CharZero (F i)] where
  ψ : K →+* Ultrafield u F
  lift : ∀ a : E, Ultrafield.mk (fun i => algebraMap ℚ (F i) ((φ a).rep i)) =
    ψ (algebraMap E K a)
  w : ∀ z : Z, AbsoluteValue (F z.1) ℝ
  extends_abv : ∀ (z : Z) (q : ℚ), w z (algebraMap ℚ (F z.1) q) = z.2.abv q

namespace Extension
variable (P : Extension φ K F)

def scaled (z : Z) : AbsoluteValue (F z.1) ℝ :=
  rescale (P.w z) (inv_pos.mpr (Places.den_pos z.2 (A.D.pos z))) (by
    rcases z with ⟨i,w|w⟩
    · exact Or.inl (inv_le_one_of_one_le₀ (le_max_left ..))
    · right
      apply nonarch_of_nat
      intro n
      rw [← map_natCast (algebraMap ℚ (F i)) n,P.extends_abv]
      exact w.isNonarchimedean.apply_natCast_le_one (by simp) (map_one _))

lemma log_scaled (z : Z) (y : F z.1) :
    Real.log (scaled A P z y) = Real.log (P.w z y) / Places.den z.2 (A.D.s z) := by
  by_cases hy : y = 0
  · simp [hy]
  change Real.log (P.w z y ^ (Places.den z.2 (A.D.s z))⁻¹) = _
  rw [Real.log_rpow ((P.w z).pos hy),mul_comm,div_eq_mul_inv]

variable [Algebra.IsAlgebraic E K]

/-- The extension embeds at every point, before passing to a full
measure subset. The normalizing factor and the base stay unchanged. -/
theorem specialize (v : V) :
    ∃ e : K →+* Bounded.H (scaled A P) v.val,
      ∀ y Y, Ultrafield.mk Y = P.ψ y →
        Tendsto (fun z : Z => Real.log (P.w z (Y z.1)) / A.D.s z)
          v.val (𝓝 (Real.log ‖e y‖)) := by
  let ψ := (Ultrafield.reindex _ v.tendsto_fst).comp P.ψ
  have hx (y : K) (Y : ∀ i, F i) (he : Ultrafield.mk Y = P.ψ y) :
      Ultrafield.mk (fun z : Z => Y z.1) = ψ y := by
    rw [show ψ y = _ from RingHom.comp_apply _ _ y,← he,Ultrafield.reindex_mk]
  have hd := Places.den_eventually (fun z : Z => z.2) A.D.pos v.val (A.nat_limit v 2)
  have hb (a : E) : ψ (algebraMap E K a) ∈ Bounded.finitePart (scaled A P) v.val := by
    rw [Bounded.mem_finitePart _ (hx _ _ (P.lift a))]
    refine ⟨Real.exp (A.log a v + 1), ?_⟩
    filter_upwards [hd,(A.log_limit v (Ultrafield.mk_rep (φ a))).eventually
      (ge_mem_nhds (lt_add_one _))] with z hz hi
    refine (Real.le_exp_log _).trans (Real.exp_le_exp.mpr ?_)
    rw [log_scaled,hz,P.extends_abv]
    exact hi
  obtain ⟨e,he⟩ := Bounded.algebraic_embed (scaled A P) ψ hb
  refine ⟨e,fun y Y hY => ?_⟩
  by_cases hy : y = 0
  · subst y
    have h0 := Ultrafield.mk_eq_zero.mp (hY.trans (map_zero _))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [v.tendsto_fst.eventually h0] with z hz
    simp [hz]
  refine ((he y _ (hx y _ hY)).log (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hy))).congr' ?_
  filter_upwards [hd] with z hz
  rw [log_scaled,hz]

def abs (v : V) : AbsoluteValue K ℝ :=
  (NormedField.toAbsoluteValue _).comp (specialize A P v).choose.injective

theorem limit (v : V) {y : K} {Y : ∀ i, F i} (hY : Ultrafield.mk Y = P.ψ y) :
    Tendsto (fun z : Z => Real.log (P.w z (Y z.1)) / A.D.s z) v.val
      (𝓝 (Real.log (abs A P v y))) :=
  (specialize A P v).choose_spec y Y hY

theorem continuous_log (y : K) : Continuous (fun v : V => Real.log (abs A P v y)) := by
  let f := fun z : Z => Real.log (P.w z ((P.ψ y).rep z.1))
  obtain ⟨g,_,hg,_⟩ := A.D.integral f (A.D.automatic fun v =>
    ⟨_,limit A P v (Ultrafield.mk_rep _)⟩)
  exact g.continuous.congr fun v => tendsto_nhds_unique (hg v) (limit A P v (Ultrafield.mk_rep _))

theorem restrict_log (v : V) (a : E) :
    Real.log (abs A P v (algebraMap E K a)) = A.log a v := by
  apply tendsto_nhds_unique (limit A P v (P.lift a))
  exact (A.log_limit v (Ultrafield.mk_rep (φ a))).congr fun z => by rw [P.extends_abv]; rfl

theorem restrict_abs (v : V) (a : E) : abs A P v (algebraMap E K a) = A.abs v a := by
  by_cases h : a = 0
  · simp [h]
  rw [← Real.exp_log ((abs A P v).pos ((map_ne_zero _).mpr h)),restrict_log,← A.log_abs,
    Real.exp_log ((A.abs v).pos h)]

theorem nonarch (v : V) : IsNonarchimedean (abs A P v) := by
  refine nonarch_of_nat _ fun n => ?_
  rw [← map_natCast (algebraMap E K) n,restrict_abs]
  exact (A.nonarch v).apply_natCast_le_one (by simp) (map_one _)

end Extension

/-- In particular the identity extension is allowed. -/
def identityExtension (φ : E →+* Ultrafield u (Rational ι)) :
    Extension φ E (Rational ι) where
  ψ := φ
  lift a := by simp [Rational]
  w z := z.2.abv
  extends_abv z q := rfl

end VojtaGVF.Adelic

end Extension
