module

public import VojtaGVF.Transfer
public import VojtaGVF.Global
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction
public import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
public import OAI.NumberTheory.Transcendence.Arith.Place.Budget
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry

section Embedding
open Filter Topology MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Transcendence.Arith
namespace VojtaGVF

namespace Bounded

variable {I E : Type} {K : I → Type} [Field E] [∀ i, Field (K i)]
  (v : ∀ i, AbsoluteValue (K i) ℝ) {u : Ultrafilter I}

/-- The two quotients have different equivalence relations. Only bounded
representatives are specialized, and we prove injectivity on a field. -/
theorem embed (φ : E →+* Ultrafield u K)
    (h : ∀ x, ∃ X : ∀ i, K i, Ultrafield.mk X = φ x ∧
      ∃ C : ℝ, ∀ᶠ i in u, v i (X i) ≤ C) :
    ∃ e : E →+* H v u, ∀ x (X : ∀ i, K i), Ultrafield.mk X = φ x →
      Tendsto (fun i => v i (X i)) u (𝓝 ‖e x‖) := by
  classical
  have lift (x : E) : ∃ y : bounded v, Ultrafield.mk y.val = φ x := by
    obtain ⟨X,hX,C,hC⟩ := h x
    let Y (i) := if v i (X i) ≤ C then X i else 0
    refine ⟨⟨Y, max C 0, fun i => ?_⟩, ?_⟩
    · dsimp only [Y]
      split
      next h => exact le_max_of_le_left h
      next => rw [map_zero]; exact le_max_right ..
    · rw [← hX, Ultrafield.mk_eq_mk]
      exact hC.mono fun _ hi => ite_eq_left hi
  choose a ha using lift
  let π : bounded v →+* Ultrafield u K := Ultrafield.mk.comp (bounded v).subtype
  have hπ (x) : π (a x) = φ x := ha x
  have desc {x y : bounded v} (he : π x = π y) : specialize v u x = specialize v u y :=
    specialize_eq _ _ (Ultrafield.mk_eq_mk.mp he)
  let e : E →+* H v u :=
    { toFun := fun x => specialize v u (a x)
      map_one' := (desc (show π (a 1) = π 1 by simp [hπ])).trans (map_one _)
      map_zero' := (desc (show π (a 0) = π 0 by simp [hπ])).trans (map_zero _)
      map_add' := fun x y => (desc (show π (a (x+y)) = π (a x + a y) by simp [hπ])).trans
        (map_add _ _ _)
      map_mul' := fun x y => (desc (show π (a (x*y)) = π (a x * a y) by simp [hπ])).trans
        (map_mul _ _ _) }
  refine ⟨e, fun x X hX => (specialize_lim v u (a x)).congr' ?_⟩
  filter_upwards [Ultrafield.mk_eq_mk.mp ((ha x).trans hX.symm)] with i hi
  rw [hi]

lemma embed_log (φ : E →+* Ultrafield u K) (l : E → ℝ)
    (h : ∀ x, ∃ X : ∀ i, K i, Ultrafield.mk X = φ x ∧
      Tendsto (fun i => Real.log (v i (X i))) u (𝓝 (l x))) :
    ∃ e : E →+* H v u, ∀ x, Real.log ‖e x‖ = l x := by
  choose X hx ht using h
  obtain ⟨e,he⟩ := embed v φ (by
    intro x
    refine ⟨X x,hx x,Real.exp (l x + 1),?_⟩
    filter_upwards [(ht x).eventually (ge_mem_nhds (lt_add_one _))] with i hi
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr hi))
  refine ⟨e,fun x => ?_⟩
  by_cases hn : x = 0
  · subst x
    have hz := Ultrafield.mk_eq_zero.mp ((hx 0).trans (map_zero φ))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (ht 0)
    filter_upwards [hz] with i hi
    simp [hi]
  exact tendsto_nhds_unique ((he x _ (hx x)).log
    (norm_ne_zero_iff.mpr ((map_ne_zero e).mpr hn))) (ht x)

end Bounded

namespace Joint
set_option maxHeartbeats 800000

variable {ι E : Type} {F : ι → Type} [Field E] [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}
  (L : ArithmeticLimit u H F φ) (v : L.V)

local notation "Site" => Σ i, Place (F i)
abbrev fibre := Bounded.H (Places.family (F := fun z : Site => F z.1)
  (fun z => z.2) L.scl_pos) (L.spot v)

/-- A continuous logarithmic observable on the fibre is realized by
an embedding into its actual completed residue field. -/
theorem logEmbedding (φ : E →+* Ultrafield u F) (b : Ultrafilter (Σ i, Place (F i)))
    (proj : Tendsto (fun z : Site => z.1) b u) {s : (Site) → ℝ} (hs : ∀ z, 0 < s z)
    (sh : Places.Shrink (fun z : Site => z.2) (s := s) b)
    (l : E → ℝ) (h : ∀ (x : E) X, Ultrafield.mk X = φ x →
      Tendsto (fun z : Site => Real.log (z.2.abv (X z.1)) / s z) b (𝓝 (l x))) :
    ∃ e : E →+* Bounded.H (Places.family (F := fun z : Site => F z.1) (fun z => z.2) hs) b, ∀ x, Real.log ‖e x‖ = l x := by
  let a (z : Site) := Places.into z.2 (hs z)
  let ψ := (Ultrafield.map (u := b) a).comp ((Ultrafield.reindex _ proj).comp φ)
  let X (x : E) (z : Site) := a z ((φ x).rep z.1)
  let p := Places.family (F := fun z : Site => F z.1) (fun z => z.2) hs
  have hx (x) : Ultrafield.mk (X x) = ψ x := by
    simp only [ψ, RingHom.comp_apply]
    conv_rhs => rw [← Ultrafield.mk_rep (φ x), Ultrafield.reindex_mk, Ultrafield.map_mk]
  refine Bounded.embed_log p ψ l fun x => ⟨X x,hx x,?_⟩
  refine (h x _ (Ultrafield.mk_rep _)).congr' ?_
  filter_upwards [Places.den_eventually _ hs _ sh] with z hd
  change _ = Real.log (Places.localNorm z.2 _ (Places.into z.2 _ ((φ x).rep z.1)))
  rw [Places.into_norm, Places.log_scaled z.2 (hs z),hd]

private lemma from_log {K : Type} [NormedField K] (w : AbsoluteValue E ℝ)
    {e : E →+* K} (h : ∀ x, Real.log ‖e x‖ = Real.log (w x)) : ∀ x, ‖e x‖ = w x := by
  intro x
  by_cases hn : x = 0
  · simp [hn]
  rw [← Real.exp_log (norm_pos_iff.mpr ((map_ne_zero e).mpr hn)),h, Real.exp_log (w.pos hn)]

/-- Extension of the limiting absolute value to the completed residue field. -/
theorem embedding : ∃ e : E →+* fibre L v, ∀ x, ‖e x‖ = L.G.abs v x := by
  obtain ⟨e,he⟩ := logEmbedding (F := F) φ (L.spot v) (L.proj v) L.scl_pos (shrink L v)
    (fun x => Real.log (L.G.abs v x)) (fun _ _ h => L.val_lim v h)
  exact ⟨e,from_log (L.G.abs v) (e := e) he⟩

theorem ultrametric : IsUltrametricDist (fibre L v) := by
  obtain ⟨e,he⟩ := embedding L v
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [← map_natCast e n, he, L.trivial_nat v n hn]

/-- The step function on the very same measured space as the heights. -/
def stepAt {I : Type} {N : I → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (w : ∀ i, Place (N i)) {s : I → ℝ} (hs : ∀ i, 0 < s i) (b : Ultrafilter I) : ℝ≥0∞ :=
  gamma (Places.fibreField w hs b)

theorem stepAt_lim {I : Type} {N : I → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    (w : ∀ i, Place (N i)) {s : I → ℝ} (hs : ∀ i, 0 < s i) (b : Ultrafilter I)
    (h : Places.Shrink w (s := s) b) :
    Tendsto (fun i => ENNReal.ofReal (ArithmeticJacobian.step (w i) / s i)) b
      (𝓝 (stepAt w hs b)) := Places.step_limit w hs b h

def gap := gamma (fibre L v)

theorem gap_limit :
    Tendsto (fun z : Site => ENNReal.ofReal (ArithmeticJacobian.step z.2 / L.scl z))
      (L.spot v) (𝓝 (gap L v)) :=
  Bounded.gamma_limit (Places.placeMesh (F := fun z : Site => F z.1)
    (fun z => z.2) L.scl_pos (L.spot v) (shrink L v))

end Joint
end VojtaGVF

end Embedding

section AlgebraicLift
open Filter Topology
namespace VojtaGVF.Bounded

variable {I E K : Type} {F : I → Type} [Field E] [Field K] [∀ i, Field (F i)]
  (w : ∀ i, AbsoluteValue (F i) ℝ) {u : Ultrafilter I}

/-- The bounded elements in a field of germs form a valuation ring,
even if the input absolute values are archimedean. The valuation ring
only records whether a representative is bounded along the filter. -/
def finitePart (u : Ultrafilter I) : ValuationSubring (Ultrafield u F) where
  toSubring := (Ultrafield.mk.comp (bounded w).subtype).range
  mem_or_inv_mem' x := by
    have lift (X : ∀ i, F i) (h : ∀ᶠ i in u, w i (X i) ≤ 1) :
        Ultrafield.mk (u := u) X ∈ (Ultrafield.mk.comp (bounded w).subtype).range := by
      let Y i := if w i (X i) ≤ 1 then X i else 0
      refine ⟨⟨Y,1,fun i => ?_⟩,Ultrafield.mk_eq_mk.mpr (h.mono fun i hi => ?_)⟩
      · dsimp only [Y]
        split <;> simp_all
      · exact ite_eq_left hi
    by_cases h : ∀ᶠ i in u, w i (x.rep i) ≤ 1
    · left
      exact (Ultrafield.mk_rep x) ▸ lift _ h
    · right
      rw [not_eventually,Ultrafilter.frequently_iff_eventually] at h
      have hi : ∀ᶠ i in u, w i (x.rep⁻¹ i) ≤ 1 := by
        filter_upwards [h] with i hi
        rw [Pi.inv_apply,map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_not_ge hi)
      have hi' := lift _ hi
      rw [Ultrafield.mk_inv,Ultrafield.mk_rep] at hi'
      exact hi'

lemma mem_finitePart {x : Ultrafield u F} {X : ∀ i, F i} (hX : Ultrafield.mk X = x) :
    x ∈ finitePart w u ↔ ∃ C : ℝ, ∀ᶠ i in u, w i (X i) ≤ C := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨C,hC⟩ := y.property
    refine ⟨C,?_⟩
    filter_upwards [Ultrafield.mk_eq_mk.mp (show Ultrafield.mk (u := u) y.val =
      Ultrafield.mk X from hy.trans hX.symm)] with i hi
    exact hi ▸ hC i
  · rintro ⟨C,hC⟩
    let Y i := if w i (X i) ≤ C then X i else 0
    refine ⟨⟨Y,max C 0,fun i => ?_⟩,?_⟩
    · dsimp only [Y]
      split
      next h => exact le_max_of_le_left h
      next => rw [map_zero]; exact le_max_right ..
    · exact (Ultrafield.mk_eq_mk.mpr (hC.mono fun _ hi => ite_eq_left hi)).trans hX

/-- Algebraicity suffices for a whole field to specialize into the
completed residue field. No extra bound on the algebraic elements or
choice of a uniform basis for the finite extensions is needed. -/
theorem algebraic_embed [Algebra E K] [Algebra.IsAlgebraic E K]
    (φ : K →+* Ultrafield u F)
    (h : ∀ x : E, φ (algebraMap E K x) ∈ finitePart w u) :
    ∃ e : K →+* H w u, ∀ x (X : ∀ i, F i), Ultrafield.mk X = φ x →
      Tendsto (fun i => w i (X i)) u (𝓝 ‖e x‖) := by
  let R := finitePart w u
  let τ : E →+* R := (φ.comp (algebraMap E K)).codRestrict R h
  refine embed w φ fun x => ⟨_,Ultrafield.mk_rep _,(mem_finitePart w (Ultrafield.mk_rep _)).mp ?_⟩
  have hi : IsIntegral R (φ x) := IsIntegral.map_of_comp_eq τ φ rfl
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [← ha]
  exact a.property

end VojtaGVF.Bounded

end AlgebraicLift

section Arch
open Filter Topology
open OAI.NumberTheory.Transcendence.Arith
namespace VojtaGVF.Arch
open Sequences Global
variable {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ}
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] (hh : Tendsto H u atTop)

def scaled (H : ι → ℝ) (i : ι) : AbsoluteValue ℂ ℝ :=
  rescale (NormedField.toAbsoluteValue ℂ) (inv_pos.mpr (lt_max_of_lt_left one_pos : 0 < max 1 (H i)))
    (.inl (inv_le_one_of_one_le₀ (le_max_left ..)))

lemma log_scaled (i : ι) (z : ℂ) :
    Real.log (scaled H i z) = Real.log ‖z‖ / max 1 (H i) := by
  by_cases hz : z = 0
  · simp [hz]
  change Real.log (‖z‖ ^ (max 1 (H i))⁻¹) = _
  rw [Real.log_rpow (norm_pos_iff.mpr hz),div_eq_inv_mul]

/-- The Favre–Gong type local comparison, also for uniformly bounded degrees.
The small field maps to units of norm one and exact germs inject. -/
theorem comparison (σ : ∀ i, F i →+* ℂ) {r : ℕ} (hr : ∀ i, Module.finrank ℚ (F i) ≤ r) :
    ∃ e : L F hh →+* Bounded.H (scaled H) u, ∀ x : L F hh,
      (∀ X : ∀ i, F i, Ultrafield.mk X = x.val →
        Tendsto (fun i => ‖σ i (X i)‖ ^ (max 1 (H i))⁻¹) u (𝓝 ‖e x‖)) ∧
      |Real.log ‖e x‖| ≤ r * number hh x ∧
      (x ≠ 0 → x.val ∈ small hh → ‖e x‖ = 1) := by
  let φ : L F hh →+* Ultrafield u (fun _ => ℂ) :=
    (Ultrafield.map σ).comp (Ultrafield.bddHeight hh).subtype
  have hX (x : L F hh) (X : ∀ i, F i) (h : Ultrafield.mk X = x.val) :
      Ultrafield.mk (fun i => σ i (X i)) = φ x := by
    change _ = Ultrafield.map σ x.val
    rw [← h, Ultrafield.map_mk]
  have hlog (x : L F hh) : ∀ᶠ i in u,
      |Real.log (scaled H i (σ i (x.val.rep i)))| ≤ r * (height (x.val.rep i) / H i) := by
    filter_upwards [hh.eventually (eventually_ge_atTop 1)] with i hi
    have hp : 0 < H i := one_pos.trans_le hi
    rw [log_scaled, max_eq_right hi, abs_div, abs_of_pos hp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((abs_log_norm_map_le _ _).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((minpoly.natDegree_le _).trans (hr i)))
        (height_nonneg _))) hp.le
  have ht (x : L F hh) :
      Tendsto (fun i => r * (height (x.val.rep i) / H i)) u (𝓝 (r * number hh x)) :=
    tendsto_const_nhds.mul (number_limit hh (x := x) (Ultrafield.mk_rep _))
  obtain ⟨e,he⟩ := Bounded.embed (scaled H) φ (fun x => by
    refine ⟨_,hX x _ (Ultrafield.mk_rep _),Real.exp (r * number hh x + 1),?_⟩
    filter_upwards [hlog x, (ht x).eventually (ge_mem_nhds (lt_add_one _))] with i hi hi'
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr ((le_abs_self _).trans (hi.trans hi'))))
  refine ⟨e,fun x => ⟨fun X h => he x _ (hX x X h),?_⟩⟩
  have hb : |Real.log ‖e x‖| ≤ r * number hh x := by
    by_cases hx : x = 0
    · have hz : number hh x = 0 := (small_iff hh x).mp (by rw [hx]; exact Subfield.zero_mem _)
      rw [hz,hx]
      simp
    have hp := norm_ne_zero_iff.mpr ((map_ne_zero e).mpr hx)
    exact le_of_tendsto_of_tendsto
      ((he x _ (hX x _ (Ultrafield.mk_rep _))).log hp).abs (ht x) (hlog x)
  refine ⟨hb, fun hx h => ?_⟩
  rw [(small_iff hh x).mp h, mul_zero, abs_nonpos_iff] at hb
  rw [← Real.exp_log (norm_pos_iff.mpr ((map_ne_zero e).mpr hx)), hb, Real.exp_zero]

end VojtaGVF.Arch

end Arch
