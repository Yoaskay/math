module

public import VojtaGVF.ModelCount
public import VojtaGVF.Constants
import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems
import OAI.NumberTheory.Vojta.Geometry.Height.Metric
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
import Mathlib.Tactic.Linarith

/-!
Identify the intrinsic truncated count and height with limits on an actual
projective model. This gives the rational sequence bound of Appendix C
directly from Theorem 5.3.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge

namespace VojtaGVF.Intrinsic
open Joint Global Sequences Model

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ Sp K} [IsProper π] {D : Set X}
  {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)} {c : X}

/-- At a moving place a regular section has size at most that of
a local frame, with strict inequality precisely on its zero locus. -/
lemma section_abs (hc : IsCenter u x v c)
    (hm : Tendsto (fun i => (v i).base) u cofinite)
    {T : X.Line} {t : X.Rawˣ} (ht : T.RegAt c t.val)
    {s : X.Raw} (hs : T.RegAt c s) :
    ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ (v i).abv ((x i).eval t.val) ∧
      ((v i).abv ((x i).eval s) < (v i).abv ((x i).eval t.val) ↔ ¬ IsUnit (s c)) := by
  filter_upwards [units_at_center hc hm (ht.frame_iff'.mp hs)] with i hi
  have hp := (v i).abv.pos (t⁻¹.isUnit.map (x i).eval).ne_zero
  have he : (v i).abv ((x i).eval t⁻¹.val) * (v i).abv ((x i).eval t.val) = 1 := by
    rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  rw [map_mul, map_mul, Pi.mul_apply, IsUnit.mul_iff, and_iff_right
      (Pi.isUnit_iff.mp t⁻¹.isUnit _), ← he, mul_le_mul_iff_right₀ hp,
      mul_lt_mul_iff_right₀ hp] at hi
  exact hi

private lemma strict_max {A B : Type} [Fintype A] [Fintype B]
    (a : A → ℝ) (b : B → ℝ) {t : ℝ} (htp : 0 < t) (ha : ∀ i, a i ≤ t) (ha' : ∃ i, ¬ a i < t)
    (hb : ∃ j, 0 < b j) :
    0 < Real.log (⨆ i, a i) - Real.log (⨆ j, b j) ↔ ∀ j, b j < t := by
  obtain ⟨i,hi⟩ := ha'
  obtain ⟨j,hj⟩ := hb
  have : Nonempty A := ⟨i⟩
  have : Nonempty B := ⟨j⟩
  have hx : (⨆ i, a i) = t :=
    le_antisymm (ciSup_le ha) ((not_lt.mp hi).trans (le_ciSup (Set.finite_range _).bddAbove i))
  have hy : 0 < ⨆ j, b j := hj.trans_le (le_ciSup (Set.finite_range _).bddAbove j)
  rw [sub_pos, hx]
  obtain ⟨m,hm⟩ := exists_eq_ciSup_of_finite (f := b)
  rw [Real.log_lt_log_iff hy htp]
  exact ⟨fun h k => lt_of_le_of_lt (le_ciSup (Set.finite_range _).bddAbove k) h,
    fun h => by rw [← hm]; exact h m⟩

omit [IsProper π] in
/-- Agreement at moving places, without a choice of SNC coordinates. -/
theorem local_agreement (M : ReductionModel π) (hd : IsClosed D) (e : Equations D)
    (hc : IsCenter u x v c) (hm : Tendsto (fun i => (v i).base) u cofinite) :
    ∀ᶠ i in u, (x i).support ∉ D →
      Stage.localCount ((x i).eval ∘ e.a) ((x i).eval ∘ e.b) (v i) =
        M.localCount D (x i) (v i) := by
  classical
  obtain ⟨t,ht⟩ := e.T.exists_frame' c
  have ha (j) := section_abs hc hm ht (e.gen.reg j c)
  have hb (j) := section_abs hc hm ht (e.reg j c)
  have hz (z : X) : z ∈ D ↔ ¬ ∃ j, IsUnit (e.b j z) := (Set.ext_iff.mp e.support z).symm
  filter_upwards [eventually_all.mpr ha, eventually_all.mpr hb, countSpec.center M hd hc hm]
    with i h k he hx
  have hs : 0 < logMax (v i).abv ((x i).eval ∘ e.a) -
      logMax (v i).abv ((x i).eval ∘ e.b) ↔ c ∈ D := by
    rw [hz, not_exists]
    have hp := (v i).abv.pos (t.isUnit.map (x i).eval).ne_zero
    obtain ⟨a,hu⟩ := e.gen.exists_isUnit c
    obtain ⟨b,hw⟩ := not_not.mp (mt (hz _).mpr hx)
    exact (strict_max _ _ hp (fun j => (h j).1) ⟨a, fun l => (h a).2.mp l hu⟩
      ⟨b, (v i).abv.pos (hw.map (x i).evalOs).ne_zero⟩).trans (forall_congr' fun j => (k j).2)
  unfold Stage.localCount once
  rw [if_congr hs rfl rfl]
  cases hv : v i with
  | inf _ => split <;> rfl
  | fin w =>
    rw [ReductionModel.localCount]
    exact if_congr (he w hv).symm (step_eq_log w) rfl

/-- The count of any finite set of defining sections differs from the
model count by a bound independent of the field and of the point. -/
theorem count_comparison (M : ReductionModel π) (hd : IsClosed D) (e : Equations D) :
    ∃ C : ℝ, ∀ {E : Type} [Field E] [NumberField E] (p : X.pt E), p.support ∉ D →
      |Stage.total (p.eval ∘ e.a) (p.eval ∘ e.b) - M.count D p| ≤ C := by
  obtain ⟨P,hP⟩ := heightSpec.uniform π (fun x v b => x.support ∉ D →
    |Stage.localCount (x.eval ∘ e.a) (x.eval ∘ e.b) v - M.localCount D x v| ≤ b)
    (fun _ _ _ _ le h hs => (h hs).trans le) (by
      intro I u F _ _ x v c hc
      rcases move_or_fix u (fun i => (v i).base) with hm|⟨b,hb⟩
      · refine ⟨0, ?_⟩
        filter_upwards [local_agreement M hd e hc hm] with i h hx
        rw [h hx, sub_self, abs_zero]
        exact le_rfl
      · refine ⟨Finsupp.single b (maxCharge b), ?_⟩
        filter_upwards [hb] with i hi _
        rw [hi, Finsupp.single_eq_same, ← hi]
        have h1 := M.localCount_nonneg D (x i) (v i)
        have h2 : M.localCount D (x i) (v i) ≤ step (v i) := Model.contact_le M D x ⟨i,v i⟩
        refine le_trans ?_ (step_le (v i))
        unfold Stage.localCount once
        split <;> rw [abs_le] <;> constructor <;> linarith)
  refine ⟨∑ᶠ b, P b, ?_⟩
  intro E _ _ p hp
  have h := Stage.finite (p.eval ∘ e.a) (p.eval ∘ e.b)
  have k := countSpec.finite_local M hd p hp
  rw [M.count_eq_mean, abs_sub_le_iff]
  exact ⟨P.weighted_sub_le h k (fun v => (abs_sub_le_iff.mp (hP p v hp)).1),
    P.weighted_sub_le k h (fun v => (abs_sub_le_iff.mp (hP p v hp)).2)⟩

private lemma scale {A B E : Type} [Fintype A] [Fintype B] [Field E] [NumberField E]
    {a : A → E} {b : B → E} (ha : a ≠ 0) (hb : b ≠ 0) {r : E} (hr : r ≠ 0) :
    Stage.total (fun j => r * a j) (fun j => r * b j) = Stage.total a b := by
  have h : (fun _ : Unit => r) ≠ 0 := fun he => hr (congrFun he ())
  have hm {I : Type} [Fintype I] {s : I → E} (hs : s ≠ 0) (w : Place E) :
      logMax w.abv (fun j => r * s j) = Real.log (w.abv r) + logMax w.abv s := by
    have eq : (⨆ i : Unit × I, w.abv r * w.abv (s i.2)) =
        ⨆ i : I, w.abv r * w.abv (s i) := by
      apply congrArg sSup
      exact (show Function.Surjective (@Prod.snd Unit I) from fun i => ⟨((),i),rfl⟩).range_comp
        (fun i => w.abv r * w.abv (s i))
    simpa [logMax, products, eq] using Stage.max_mul w.abv h hs
  unfold Stage.total
  refine finsum_congr fun w => ?_
  rw [Stage.localCount, Stage.localCount, hm ha, hm hb, add_sub_add_left_eq_sub]

variable {H : ι → ℝ} {hh : Tendsto H u atTop} {z : X.pt (L F hh)}

section Generic
variable [IsIntegral X]

/-- Realize the generic point in the bounded height field. -/
theorem generic_point (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hh : Tendsto H u atTop) (hb : Growth u H x) :
    ∃ z : X.pt (L F hh), z.support = genericPoint X ∧
      ∀ s : X.Raw, X.RegAt (genericPoint X) s →
        Ultrafield.mk (fun i => (x i).eval s) = (z.eval s).val := by
  let f : X.Fn →+* L F hh := (genericMap hx).codRestrict _ fun t =>
    Ultrafield.mk_mem_bddHeight.mpr (hb t)
  refine ⟨X.ptFn.map f, by rw [Scheme.pt.support_map, X.support_ptFn], fun s hs => ?_⟩
  rw [Scheme.pt.eval_map, X.eval_ptFn]
  exact (Ultrafield.mk_eq_mk.mpr (eval_eq hx hs (f := X.atGen s) rfl)).symm

end Generic

/-- For a whole linear system one common scalar suffices. Section
representatives need not be regular as functions in a chosen trivialization. -/
lemma normalize (hz : ∀ s : X.Raw, X.RegAt c s →
    Ultrafield.mk (fun i => (x i).eval s) = (z.eval s).val) (T : X.Line) :
    ∃ r : ∀ i, F i, (∀ᶠ i in u, r i ≠ 0) ∧ ∀ s : X.Raw, T.RegAt c s →
      Ultrafield.mk (fun i => r i * (x i).eval s) = (z.eval s).val := by
  obtain ⟨t,ht⟩ := T.exists_frame' c
  let a := (z.eval t.val).val
  have hn : a ≠ 0 := ((t.isUnit.map z.eval).map (Ultrafield.bddHeight hh).subtype).ne_zero
  have hp : ∀ᶠ i in u, a.rep i ≠ 0 :=
    Ultrafield.mk_ne_zero.mp ((Ultrafield.mk_rep a).trans_ne hn)
  refine ⟨fun i => a.rep i * (x i).eval t⁻¹.val, hp.mono fun i hi =>
    mul_ne_zero hi (t⁻¹.isUnit.map (x i).eval).ne_zero, fun s hs => ?_⟩
  let w (i) := (x i).eval t⁻¹.val
  let y (i) := (x i).eval s
  have he : Ultrafield.mk (w * y) = (z.eval (t⁻¹.val * s)).val := by
    have h := hz _ (ht.frame_iff'.mp hs)
    simp only [map_mul] at h
    rw [map_mul z.eval]
    exact h
  change Ultrafield.mk (a.rep * w * y) = _
  rw [mul_assoc, map_mul, Ultrafield.mk_rep, he]
  change (z.eval t.val * z.eval (t⁻¹.val * s)).val = _
  rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul]

section Limits
variable [IsProjective π] {T : X.Line} {g : X → ℝ}
  (hz : ∀ s : X.Raw, X.RegAt c s → Ultrafield.mk (fun i => (x i).eval s) = (z.eval s).val)

include hz in
private lemma generated_limit (π : X ⟶ Sp K) [IsProjective π] (hg : IsWeil T g)
    {J : Type} [Fintype J] {a : J → X.Raw} (ha : T.Generates a) :
    Tendsto (fun i => g (x i).support / H i) u (𝓝 (secHeight z a)) := by
  have := IsProjective.isProper π
  obtain ⟨r, hr, he⟩ := normalize hz T
  obtain ⟨C,hC⟩ := hg.projective heightSpec.toCenterSpec π ha
  have ht := represented hh (x := z.eval ∘ a)
    (X := fun n j => r n * (x n).eval (a j)) (fun j => he _ (ha.reg j _))
  refine normalize_error hh ht (C := C) ?_
  filter_upwards [hr] with i hi
  rw [projectiveHeight_mul (Set.finite_range _) hi]
  exact hC _

include hz in
/-- The limit of every Weil representative is the intrinsic GVF height. -/
theorem line_limit [IsIntegral X] (hg : IsWeil T g) :
    Tendsto (fun i => g (x i).support / H i) u
      (𝓝 (lineHeight z (SmallField.constants hh π z) T)) := by
  obtain ⟨A,I,J,_,_,a,b,ha,hb⟩ := presentation π T
  obtain ⟨f,hf⟩ := heightSpec.exists_height π A
  rw [lineHeight_eq _ _ ha hb]
  have h := (generated_limit hz π (heightSpec.mul hf hg) hb).sub (generated_limit hz π hf ha)
  exact h.congr fun i => by rw [← sub_div, add_sub_cancel_left]

include hz in
/-- The intrinsic reduced count is the normalized limit on any chosen
proper model. The whole closed set is counted once per place. -/
theorem reduced_limit (M : ReductionModel π) (hd : IsClosed D) (e : Equations D)
    (hz' : z.support ∉ D) (hx : ∀ᶠ i in u, (x i).support ∉ D) :
    Tendsto (fun i => M.count D (x i) / H i) u
      (𝓝 (reduced z D)) := by
  obtain ⟨r, hr, he⟩ := normalize hz e.T
  obtain ⟨C,hC⟩ := count_comparison M hd e
  have ht := count_limit z (SmallField.constants hh π z) e hz'
    (x := fun n j => r n * (x n).eval (e.a j))
    (y := fun n j => r n * (x n).eval (e.b j))
    (fun j => he _ (e.gen.reg j _)) (fun j => he _ (e.reg j _))
  refine normalize_error hh ht (C := C) ?_
  filter_upwards [hr,hx] with i hi hk
  obtain ⟨a,ha⟩ := e.gen.exists_isUnit (x i).support
  obtain ⟨b,hb⟩ := not_not.mp (show ¬ (x i).support ∈ zeros e.b by rwa [e.support])
  have hA : (x i).eval ∘ e.a ≠ 0 := fun h => (ha.map (x i).evalOs).ne_zero (congrFun h a)
  have hB : (x i).eval ∘ e.b ≠ 0 := fun h => (hb.map (x i).evalOs).ne_zero (congrFun h b)
  have hs := scale hA hB hi
  have h := hC _ hk
  rw [abs_sub_comm, ← hs] at h
  exact h

end Limits

section Rational
variable [IsProjective π] [IsIntegral X] {f g : X → ℝ} {A : X.Line} {y : ι → X.pt ℚ}

omit [IsProper π] in
/-- For a rational family, the two normalized limits in Theorem 5.3
are the ordinary Weil height and the reduction count on M. -/
theorem rational_limits (M : ReductionModel π) (snc : SNC π D) (wf : IsWeil (logCanonical π D) f)
    (hy : Tendsto (fun i => (y i).support) u (𝓝 (genericPoint X))) (hh : Tendsto H u atTop)
    (hb : Growth u H y) :
    ∃ a b : ℝ, Tendsto (fun i => f (y i).support / H i) u (𝓝 a) ∧
      Tendsto (fun i => M.count D (y i) / H i) u (𝓝 b) ∧ a ≤ b := by
  have := IsProjective.isProper π
  obtain ⟨z,hz,he⟩ := generic_point hy hh hb
  obtain ⟨e⟩ := equations π snc.isClosed
  have ha := generic_avoid snc.isClosed (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  exact ⟨_,_,line_limit he wf, reduced_limit he M snc.isClosed e (hz.symm ▸ ha)
    (hy.eventually (snc.isClosed.isOpen_compl.mem_nhds ha)), SmallField.rational_base hh z hz snc⟩

omit [IsProper π] in
/-- The sequence inequality of Appendix C, for any filter. Here we use
the spectral proof of Theorem 5.3 on each refining ultrafilter. -/
theorem rational_limsup {p : Filter ι} (M : ReductionModel π) (snc : SNC π D)
    (wf : IsWeil (logCanonical π D) f) (b : Big A) (wg : IsWeil A g)
    (hy : Tendsto (fun i => (y i).support) p (𝓝 (genericPoint X))) (hh : Tendsto H p atTop)
    (hg : ∃ C : ℝ, ∀ᶠ i in p, g (y i).support ≤ C * H i) :
    limsup (fun i => ((f (y i).support - M.count D (y i)) / H i : ℝ) : ι → EReal) p ≤ 0 := by
  have := IsProjective.isProper π
  obtain ⟨C,hC⟩ := hg
  refine Model.limsup_nonpos fun δ hδ => ?_
  apply le_principal_iff.mp
  refine le_iff_ultrafilter.mpr fun u hu => le_principal_iff.mpr ?_
  have h := hy.mono_left hu
  have hd := hh.mono_left hu
  obtain ⟨a,c,ha,hc,hac⟩ := rational_limits M snc wf h hd
    (growth_of_big h π b wg hd ⟨C,hC.filter_mono hu⟩)
  have hlt : a - c < δ := (sub_nonpos.mpr hac).trans_lt hδ
  exact ((ha.sub hc).eventually (ge_mem_nhds hlt)).mono fun i hi => by
    rw [sub_div]
    exact hi

end Rational

end VojtaGVF.Intrinsic
