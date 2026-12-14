module

public import VojtaGVF.MarkedLocal
public import VojtaGVF.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

section MarkedIntegral
open Filter Topology MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace VojtaGVF.Marked

variable {ι M E I T : Type} {J : I → Type} [Field M] [Field E] [Algebra M E]
  [Fintype I] [Nonempty I] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u (fun _ => ℚ)}
  (L : ArithmeticLimit u H (fun _ => ℚ) φ)

/-- Intersection of the reductions of a point and a mark in primitive
coordinates. No integral or monic representative has to be picked. -/
def hits (w : AbsoluteValue ℚ ℝ) (m : Marks ℚ J) (x : I → ℚ) :=
  ∃ i j, w (form (m i j) (x i)) < Projective.normMax w (coeff (m i j)) * max 1 (w (x i))

open scoped Classical in
def radical (m : Marks ℚ J) (x : I → ℚ) : ℝ :=
  ∑ᶠ w : Place ℚ, w.weight * (if hits w.abv m x then step w else 0)

omit [∀ i, Nonempty (J i)] in
theorem hits_iff (w : AbsoluteValue ℚ ℝ) {m : Marks ℚ J} {x : I → ℚ}
    (hr : Regular m x) (hx : ∀ i, x i ≠ 0) :
    hits w m x ↔ 0 < unionLog w m x := by
  have h (i : I) (j : Option (J i)) :
      w (form (m i j) (x i)) < Projective.normMax w (coeff (m i j)) * max 1 (w (x i)) ↔
        0 < contact w (m i j) (x i) := by
    have hc : coeff (m i j) ≠ 0 := by
      intro he
      have ha : (m i j).1 = 0 := congrFun he true
      have hb : (m i j).2 = 0 := congrFun he false
      exact hr i j (by simp [form,ha,hb])
    have h1 := Projective.pos w hc
    have h2 : 0 < max 1 (w (x i)) := lt_of_lt_of_le one_pos (le_max_left ..)
    rw [← Real.log_lt_log_iff (w.pos (hr i j)) (mul_pos h1 h2),
      Real.log_mul h1.ne' h2.ne', log_size (hx i), contact, sub_pos]
    simp only [Function.comp_def, Algebra.algebraMap_self_apply, logMax, Projective.normMax]
  let c (a : Σ i, Option (J i)) := contact w (m a.1 a.2) (x a.1)
  change _ ↔ 0 < largest c
  constructor
  · rintro ⟨i,j,hij⟩
    exact ((h i j).mp hij).trans_le (le_largest c ⟨i,j⟩)
  · obtain ⟨⟨i,j⟩,he⟩ := largest_eq c
    rw [he]
    exact fun hh => ⟨i,j,(h i j).mpr hh⟩

variable {m : Marks M J} {x : I → E} {P : ι → Marks ℚ J} {X : ι → I → ℚ}

/-- The two coefficients of a representative satisfy the specialization
law, allowing either one of them to vanish. -/
def Represents (φ : E →+* Ultrafield u (fun _ => ℚ)) (m : Marks M J) (P : ι → Marks ℚ J) :=
  ∀ i j b, Ultrafield.mk (fun n => coeff (P n i j) b) = φ (algebraMap M E (coeff (m i j) b))

omit [Fintype I] [Nonempty I] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] in
theorem Represents.eval (hp : Represents φ m P) (hX : ∀ i, Ultrafield.mk (fun n => X n i) = φ (x i))
    (i : I) (j : Option (J i)) :
    Ultrafield.mk (fun n => form (P n i j) (X n i)) = φ (form (m i j) (x i)) := by
  change Ultrafield.mk ((fun n => coeff (P n i j) true) * (fun n => X n i) +
    (fun n => coeff (P n i j) false)) = _
  rw [map_add, map_mul, hp i j true, hp i j false, hX, form, map_add, map_mul]
  rfl

omit [Fintype I] [Nonempty I] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] in
theorem Represents.separated (hp : Represents φ m P) (hm : ∀ᶠ n in u, Separated (P n)) :
    Separated m := by
  intro i j l hj
  have hn : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => delta (P n i j) (P n i l)) ≠ 0 :=
    Ultrafield.mk_ne_zero.mpr (hm.mono fun _ h => h _ _ _ hj)
  change Ultrafield.mk ((fun n => coeff (P n i j) true) * (fun n => coeff (P n i l) false) -
    (fun n => coeff (P n i l) true) * (fun n => coeff (P n i j) false)) ≠ 0 at hn
  rw [map_sub,map_mul,map_mul,hp,hp,hp,hp,← map_mul φ,← map_mul φ,← map_sub φ,
    ← map_mul,← map_mul,← map_sub] at hn
  exact (map_ne_zero (algebraMap M E)).mp ((map_ne_zero φ).mp hn)

omit [Nonempty I] [∀ i, Nonempty (J i)] in
lemma regular_stages {q : Marks M J} {y : I → E} (hr : Regular q y) (hp : Represents φ q P)
    (hx : ∀ i, Sequences.values u X i = φ (y i)) :
    ∀ᶠ n in u, Regular (P n) (X n) := by
  have hX (i) : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => X n i) = φ (y i) := hx i
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    Ultrafield.mk_ne_zero.mp ((hp.eval hX i j).symm ▸ (_root_.map_ne_zero φ).mpr (hr _ _))

omit [Nonempty I] [Fintype I] [∀ i, Nonempty (J i)] [∀ i, Fintype (J i)] in
lemma regular_lift {q : Marks M J} {y : I → E}
    (hr : ∀ᶠ n in u, Regular (P n) (X n)) (hp : Represents φ q P)
    (hx : ∀ i, Sequences.values u X i = φ (y i)) : Regular q y := by
  have hX (i) : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => X n i) = φ (y i) := hx i
  intro i j
  apply (map_ne_zero φ).mp
  rw [← hp.eval hX i j]
  exact Ultrafield.mk_ne_zero.mpr (hr.mono fun _ hw => hw i j)

omit [∀ i, Nonempty (J i)] in
theorem unionTest (hr : Regular m x) (hp : Represents φ m P)
    (hX : ∀ i, Ultrafield.mk (fun n => X n i) = φ (x i)) :
    Joint.Test L (fun z => unionLog z.2.abv (P z.1) (X z.1))
      (fun v => unionLog (L.G.abs v) m x) := by
  unfold unionLog
  apply Joint.Test.sup
  rintro ⟨i,j⟩
  have hc : (algebraMap M E) ∘ coeff (m i j) ≠ 0 := by
    intro he
    have ha : algebraMap M E (m i j).1 = 0 := congrFun he true
    have hb : algebraMap M E (m i j).2 = 0 := congrFun he false
    exact hr i j (by rw [form,ha,hb,zero_mul,zero_add])
  have h1 := Joint.logMaxTest L hc (hp i j)
  have h2 := (Joint.Test.zero L).max (Joint.Test.log L (hX i))
  have h3 := Joint.Test.log L (hp.eval hX i j)
  exact (h1.add h2).sub h3

omit [∀ i, Nonempty (J i)] in
theorem unionIntegral (hr : Regular m x) (hx : ∀ i, x i ≠ 0)
    (hp : Represents φ m P) (hX : ∀ i, Ultrafield.mk (fun n => X n i) = φ (x i)) :
    Integrable (fun v => cutoff (unionLog (L.G.abs v) m x) (Joint.gap L v)) L.G.μ ∧
    Tendsto (fun n => radical (P n) (X n) / H n) u
      (𝓝 (∫ v, cutoff (unionLog (L.G.abs v) m x) (Joint.gap L v) ∂L.G.μ)) := by
  obtain ⟨hi,hl⟩ := Joint.countIntegral (unionTest L hr hp hX)
  have he := regular_stages hr hp (X := X) hX
  have hn : ∀ᶠ n in u, ∀ i, X n i ≠ 0 :=
    eventually_all.mpr fun i => Ultrafield.mk_ne_zero.mp ((hX i).symm ▸ (map_ne_zero φ).mpr (hx _))
  refine ⟨hi, hl.congr' ?_⟩
  filter_upwards [he,hn] with n hnr hnx
  simp only [radical, Joint.once, hits_iff _ hnr hnx]

def weighted (J : I → Type) [∀ i, Fintype (J i)] (h : I → ℝ) :=
  ∑ i, ((Fintype.card (J i) : ℝ) - 1) * h i

omit [Nonempty I] [∀ i, Nonempty (J i)] in
lemma rowIntegral (m : Marks M J) (x : I → E) :
    Integrable (fun v => ∑ i, row (L.G.abs v) (m i) (x i)) L.G.μ ∧
    (∫ v, ∑ i, row (L.G.abs v) (m i) (x i) ∂L.G.μ) =
      weighted J (fun i => ∫ v, Joint.positiveLog L (x i) v ∂L.G.μ) := by
  let f i (v : L.V) := ((Fintype.card (J i) : ℝ) - 1) * size (L.G.abs v) (x i)
  let g i (v : L.V) := ∑ j, Real.log (L.G.abs v (form (m i j) (x i)))
  have h1 (i) : Integrable (f i) L.G.μ :=
    (Joint.numberHeight L (Ultrafield.mk_rep (φ (x i)))).1.const_mul _
  have h2 (i) : Integrable (g i) L.G.μ :=
    integrable_finsetSum _ fun _ _ => L.G.integrable _
  have hi (i) : Integrable (fun v => row (L.G.abs v) (m i) (x i)) L.G.μ :=
    (h1 i).sub (h2 i)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫ v, f i v - g i v ∂L.G.μ) = _
  rw [integral_sub (h1 i) (h2 i)]
  have he : (∫ v, g i v ∂L.G.μ) = 0 := by
    unfold g
    rw [integral_finsetSum _ (fun _ _ => L.G.integrable _)]
    exact Finset.sum_eq_zero fun _ _ => L.G.prod_eq _
  rw [he, sub_zero, show f i = (fun v => ((Fintype.card (J i) : ℝ) - 1) *
    Joint.positiveLog L (x i) v) from rfl, integral_const_mul]

variable [CharZero M] [CharZero E] [Algebra.EssFiniteType ℚ E] [Countable M]

omit [Fintype I] [Nonempty I] [CharZero M] [CharZero E] [Algebra.EssFiniteType ℚ E] in
lemma trivial_ae (hs : ∀ a : M, Tendsto (fun n => height ((φ (algebraMap M E a)).rep n) / H n)
    u (𝓝 0)) : ∀ᵐ v ∂L.G.μ, Trivial (L.G.abs v) M := by
  apply ae_all_iff.mpr
  intro a
  by_cases h : a = 0
  · exact .of_forall fun _ hn => (hn h).elim
  filter_upwards [Joint.smallUnit L (Ultrafield.mk_rep (φ (algebraMap M E a)))
    ((map_ne_zero _).mpr h) (hs a)] with v hv _
  exact hv

set_option maxHeartbeats 500000 in
/-- The integral form of the marked-line inequality. The field of definition
of all marks is height-zero, while the points form a relative transcendence
basis. The choices of ratios run independently through all rows. -/
theorem integralBound (hh : Tendsto H u atTop)
    (hb : ∀ z, ∃ C, ∀ᶠ n in u, height ((φ z).rep n) ≤ C * H n)
    (hs : ∀ a : M, Tendsto (fun n => height ((φ (algebraMap M E a)).rep n) / H n) u (𝓝 0))
    [Fintype T] {t : T → M} (ht : IsTranscendenceBasis ℚ t)
    (hx : IsTranscendenceBasis M x) (hm : Separated m)
    (hp : Represents φ m P) (hX : ∀ i, Ultrafield.mk (fun n => X n i) = φ (x i)) :
    weighted J (fun i => ∫ v, Joint.positiveLog L (x i) v ∂L.G.μ) ≤
      ∫ v, cutoff (unionLog (L.G.abs v) m x) (Joint.gap L v) ∂L.G.μ := by
  classical
  have hr := hm.regular hx.1
  have hu := trivial_ae L hs
  have hn := atlas_ne hr ht.1.ne_zero
  have hJ := jacobian_ne hm hr ht.1.ne_zero
  have hbnd := Joint.chartIntegral L hh hb (mixedBasis ht hx) (atlas m x t) hn
    (jacobian m x t) (fun a => (determinant ht hx _ _ (fun i => hr i (some (a i)))
      (fun i => hr i none)).symm) hJ
  obtain ⟨hri,hre⟩ := rowIntegral L m x
  rw [← hre]
  refine le_trans ?_ (le_trans hbnd ?_)
  · have hint := (Joint.Test.sup fun a =>
      Joint.Test.log L (Ultrafield.mk_rep (φ (jacobian m x t a)))).integral.1
    apply integral_mono_ae hri hint
    filter_upwards [hu] with v hv
    exact lower (L.G.nonarch v) hv hm hr hx.1.ne_zero ht.1.ne_zero
  · have hint := (Joint.jointPenalty L
      (fun p : (∀ i, J i) × (I ⊕ T) => atlas m x t p.1 p.2) (fun p => hn p.1 p.2)
      (fun p => Ultrafield.mk_rep (φ (atlas m x t p.1 p.2)))).1
    apply integral_mono_ae hint (unionIntegral L hr hx.1.ne_zero hp hX).1
    filter_upwards [hu] with v hv
    exact ENNReal.toReal_mono (ne_of_lt ((min_le_left ..).trans_lt ENNReal.ofReal_lt_top))
      (min_le_min (ENNReal.ofReal_le_ofReal
        (atlas_le (L.G.nonarch v) hv hr hx.1.ne_zero ht.1.ne_zero)) le_rfl)

end VojtaGVF.Marked

end MarkedIntegral

section Marked
open Filter Topology MeasureTheory IntermediateField
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace VojtaGVF.Marked
open Sequences

variable {ι I : Type} {J : I → Type} [Fintype I] [Nonempty I]
  [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
  {u : Ultrafilter ι} {H R : ι → ℝ}

/-- Conclusion with limits asserted to exist, including eventual avoidance of the marks. -/
def JointBound (u : Ultrafilter ι) (H : ι → ℝ) (P : ι → Marks ℚ J) (X : ι → I → ℚ) :=
  (∀ᶠ n in u, Regular (P n) (X n)) ∧
  ∃ h : I → ℝ, ∃ r : ℝ,
    (∀ i, Tendsto (fun n => height (X n i) / H n) u (𝓝 (h i))) ∧
    Tendsto (fun n => radical (P n) (X n) / H n) u (𝓝 r) ∧
    weighted J h ≤ r

omit [Fintype I] [Nonempty I] in
lemma basis_of_adjoin {U M : Type} [Field U] [Field M] [Algebra M U] {y : I → U}
    (hy : AlgebraicIndependent M y) :
    IsTranscendenceBasis M (fun i => (⟨y i, subset_adjoin _ _ (Set.mem_range_self i)⟩ :
      adjoin M (Set.range y))) := by
  let E := adjoin M (Set.range y)
  let x i : E := ⟨y i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hg : E ≤ (adjoin M (Set.range x)).map E.val := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨x i, subset_adjoin _ _ (Set.mem_range_self _), rfl⟩
  change IsTranscendenceBasis M x
  refine tb_iff.mpr ⟨AlgebraicIndependent.of_comp E.val hy, top_unique ?_⟩
  refine le_trans ?_ (le_acl _)
  intro z _
  obtain ⟨b,hb,hz⟩ := hg z.2
  exact (show b = z from E.val.injective hz) ▸ hb

lemma finite_basis (M : Type) [Field M] [CharZero M] [Algebra.EssFiniteType ℚ M] :
    ∃ (T : Type) (_ : Fintype T) (t : T → M), IsTranscendenceBasis ℚ t := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ M
  have := (kaehlerBasis hs).linearIndependent.finite
  exact ⟨s,Fintype.ofFinite _,_,hs⟩

variable {P : ι → Marks ℚ J} {X : ι → I → ℚ}

omit [∀ i, Nonempty (J i)] [Nonempty I] in
theorem JointBound.eventually (h : JointBound u H P X) (hh : Tendsto H u atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in u, Regular (P n) (X n) ∧
      weighted J (fun i => height (X n i)) ≤ radical (P n) (X n) + ε * H n := by
  obtain ⟨hr,w,r,hw,hl,hw'⟩ := h
  have hsum : Tendsto (fun n => weighted J (fun i => height (X n i)) / H n) u (𝓝 (weighted J w)) := by
    simp only [weighted, Finset.sum_div, mul_div_assoc]
    exact tendsto_finsetSum _ fun i _ => (hw i).const_mul _
  filter_upwards [hr,(hsum.sub hl).eventually (gt_mem_nhds ((sub_nonpos.mpr hw').trans_lt he)),
    hh.eventually (eventually_gt_atTop 0)] with n hn hi hn'
  rw [← sub_div, div_lt_iff₀ hn', sub_lt_iff_lt_add, add_comm] at hi
  exact ⟨hn,hi.le⟩

set_option maxHeartbeats 600000 in
theorem fromField (hh : Tendsto H u atTop)
    {M : Subfield (Q u)} [Algebra.EssFiniteType ℚ M] (hs : M ≤ k hh)
    (hb : ∀ i, values u X i ∈ Ultrafield.bddHeight hh)
    (hy : AlgebraicIndependent M (values u X))
    {m : Marks M J} (hm : Separated m)
    (hp : ∀ i j b, Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => coeff (P n i j) b) =
      (coeff (m i j) b).val) :
    JointBound u H P X := by
  let y := values u X
  let E := adjoin M (Set.range y)
  have hfg : Algebra.EssFiniteType M E := essFiniteType_iff.mpr
    (fg_adjoin_of_finite (Set.finite_range _))
  have := Algebra.EssFiniteType.comp ℚ M E
  have := countableField M
  have := countableField E
  have hf : E.toSubfield ≤ Ultrafield.bddHeight hh := by
    refine adjoin_le_subfield _ _ ?_ ?_
    · rintro _ ⟨a,rfl⟩
      exact small_le hh (hs a.2)
    · rintro _ ⟨i,rfl⟩
      exact hb i
  let x i : E := ⟨y i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  let φ := E.val.toRingHom
  have hφ : ∀ z, ∃ C, ∀ᶠ n in u, height ((φ z).rep n) ≤ C * H n :=
    fun z => Ultrafield.mem_bddHeight.mp (hf z.2)
  obtain ⟨A⟩ := Adelic.ordinary hh φ hφ
  let L := A.asLimit
  have h0 : ∀ a : M, Tendsto (fun n => height ((φ (algebraMap M E a)).rep n) / H n) u (𝓝 0) :=
    fun a => hs a.2
  have hx : IsTranscendenceBasis M x := basis_of_adjoin hy
  obtain ⟨T,hT,t,ht⟩ := finite_basis M
  have hP : Represents φ m P := hp
  have hX : ∀ i, Ultrafield.mk (fun n => X n i) = φ (x i) := fun _ => rfl
  have hr := hm.regular hx.1
  exact ⟨regular_stages hr hP (X := X) hX, _, _,
    fun i => (Joint.numberHeight L (hX i)).2,
    (unionIntegral L hr hx.1.ne_zero hP hX).2,
    integralBound L hh hφ h0 ht hx hm hP hX⟩

/-- A useful strengthening. The marks lie in a small subfield S and it
suffices that the points are independent over S, even when S is strictly
smaller than the field of all normalized-height-zero elements. -/
theorem fromSubfield (hh : Tendsto H u atTop)
    {S : Subfield (Q u)} (hs : S ≤ k hh)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hy : AlgebraicIndependent S (values u X))
    (hp : ∀ i j b, Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => coeff (P n i j) b) ∈ S)
    (hm : ∀ᶠ n in u, Separated (P n)) :
    JointBound u H P X := by
  classical
  let c (a : (Σ i, Option (J i)) × Bool) : Q u :=
    Ultrafield.mk (fun n => coeff (P n a.1.1 a.1.2) a.2)
  let M := (adjoin ℚ (Set.range c)).toSubfield
  have hM : M ≤ S := by
    refine adjoin_le_subfield _ _ ?_ ?_
    · rintro _ ⟨q,rfl⟩
      change (q : Q u) ∈ S
      rw [← map_ratCast S.subtype]
      exact (q : S).2
    · rintro _ ⟨a,rfl⟩
      exact hp _ _ _
  have : Algebra.EssFiniteType ℚ M :=
    essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range c))
  have hM' : AlgebraicIndependent M (values u X) :=
    AlgebraicIndependent.of_ringHom_of_comp_eq (Subfield.inclusion hM) (RingHom.id (Q u))
      hy (Subfield.inclusion hM).injective rfl
  let a i j b : M := ⟨c (⟨i,j⟩,b), subset_adjoin _ _ (Set.mem_range_self _)⟩
  let m : Marks M J := fun i j => (a i j true, a i j false)
  refine fromField hh (hM.trans hs) (fun i => Ultrafield.mk_mem_bddHeight.mpr (hb i)) hM'
    (m := m) ?_ (fun i j b => by cases b <;> rfl)
  exact Represents.separated (φ := M.subtype) (m := m)
    (fun i j b => by cases b <;> rfl) hm

/-- The marked-line theorem, with one rational prime counted only once
across all factors and all marks. The extension field of sequences has the
same algebraic relations as its bounded-height subfield. -/
theorem joint (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hy : AlgebraicIndependent (k hh) (values u X))
    (hp : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b))
    (hm : ∀ᶠ n in u, Separated (P n)) :
    JointBound u H P X :=
  fromSubfield hh le_rfl hb hy (fun i j b => mk_mem_small.mpr (hp i j b)) hm

end VojtaGVF.Marked

end Marked

section Criterion
open Filter Topology
namespace VojtaGVF.Marked
open Sequences Relations

variable {ι I : Type} {J : I → Type} [Fintype I] [Nonempty I]
  [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
  {u : Ultrafilter ι} {H R : ι → ℝ}

/-! Keep the height of a projective mark in the statement. Only its
representative in the proof needs individually small coordinates. -/

private def scale (p : ℚ × ℚ) : ℚ :=
  if p.1 = 0 then (if p.2 = 0 then 1 else p.2⁻¹) else p.1⁻¹

private lemma scale_ne (p : ℚ × ℚ) : scale p ≠ 0 := by
  unfold scale
  split_ifs <;> simp_all

private def normalize (p : ℚ × ℚ) : ℚ × ℚ := (scale p * p.1, scale p * p.2)

private lemma coeff_normalize (p : ℚ × ℚ) (b : Bool) :
    coeff (normalize p) b = scale p * coeff p b := by cases b <;> rfl

private lemma normalize_bound (p : ℚ × ℚ) (b : Bool) :
    height (coeff (normalize p) b) ≤ projectiveHeight (coeff p) := by
  by_cases h : p.1 = 0 ∧ p.2 = 0
  · rcases h with ⟨h₁,h₂⟩
    rw [coeff_normalize, show coeff p b = 0 by cases b <;> simp [coeff,h₁,h₂],
      mul_zero,height_zero]
    exact projectiveHeight_nonneg _
  have ho : 1 ∈ Set.range (coeff (normalize p)) := by
    by_cases h₁ : p.1 = 0
    · have h₂ : p.2 ≠ 0 := fun h₂ => h ⟨h₁,h₂⟩
      exact ⟨false,by simp [coeff,normalize,scale,h₁,h₂]⟩
    · exact ⟨true,by simp [coeff,normalize,scale,h₁]⟩
  refine (height_le_affineHeight (Set.finite_range _) b).trans_eq ?_
  rw [affineHeight_of_one ho, funext (coeff_normalize p),
    projectiveHeight_mul (Set.finite_range _) (scale_ne _)]

private lemma form_normalize (p : ℚ × ℚ) (x : ℚ) :
    form (normalize p) x = scale p * form p x := by
  simp only [normalize,form,Algebra.algebraMap_self_apply]
  ring

private def normalized (m : Marks ℚ J) : Marks ℚ J := fun i j => normalize (m i j)

omit [Fintype I] [Nonempty I] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] in
private lemma separated_normalized {m : Marks ℚ J} (h : Separated m) :
    Separated (normalized m) := by
  intro i j l hj
  have he (a b : ℚ × ℚ) : delta (normalize a) (normalize b) = scale a * scale b * delta a b := by
    simp only [normalize,delta]; ring
  unfold normalized
  rw [he]
  exact mul_ne_zero (mul_ne_zero (scale_ne _) (scale_ne _)) (h i j l hj)

omit [Fintype I] [Nonempty I] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] in
private lemma regular_normalized (m : Marks ℚ J) (x : I → ℚ) :
    Regular (normalized m) x ↔ Regular m x := by
  simp [Regular,normalized,form_normalize,scale_ne]

omit [Fintype I] [Nonempty I] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] in
private lemma radical_normalized (m : Marks ℚ J) (x : I → ℚ) :
    radical (normalized m) x = radical m x := by
  classical
  unfold radical
  refine finsum_congr fun w => ?_
  have he : hits w.abv (normalized m) x ↔ hits w.abv m x := by
    refine exists_congr fun i => exists_congr fun j => ?_
    have hpos := w.abv.pos (scale_ne (m i j))
    simp only [normalized,form_normalize,Projective.normMax,coeff_normalize,map_mul,
      ← Real.mul_iSup_of_nonneg hpos.le,mul_assoc,mul_lt_mul_iff_right₀ hpos]
  exact congrArg (w.weight * ·) (if_congr he rfl rfl)

variable {P : ι → Marks ℚ J} {X : ι → I → ℚ}

/-- Two scales. R measures how small the coefficients of algebraic
relations may be. H is the normalization for the actual inequality. -/
theorem twoScales (hh : Tendsto H u atTop) (hr : Tendsto R u atTop) (hrh : ∀ᶠ n in u, R n ≤ H n)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hy : AlgebraicIndependent (k hr) (values u X))
    (hp : ∀ i j, Tendsto (fun n => projectiveHeight (coeff (P n i j)) / R n) u (𝓝 0))
    (hm : ∀ᶠ n in u, Separated (P n)) :
    JointBound u H P X := by
  have hc (i j b) : Tiny u R (fun n => coeff (normalized (P n) i j) b) := by
    apply tiny_bound hr (hp i j)
    filter_upwards [hr.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (normalize_bound _ _) hn
  have h := fromSubfield hh (small_mono hr hh hrh) hb hy
    (P := fun n => normalized (P n)) (fun i j b => mk_mem_small.mpr (hc i j b))
    (hm.mono fun _ h => separated_normalized h)
  simpa only [JointBound,regular_normalized,radical_normalized] using h

/-- Appendix C. The degree is chosen before δ. The proof is non-effective. -/
theorem finiteCriterion (J : I → Type) [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (C ε : ℝ) (he : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ H₀ : ℝ, 1 ≤ H₀ ∧
      ∀ H : ℝ, H₀ ≤ H → ∀ m : Marks ℚ J, Separated m → ∀ x : I → ℚ,
      (∀ i, height (x i) ≤ C * H) → (∀ i j, projectiveHeight (coeff (m i j)) ≤ η * H) →
      NoRelation D (δ * H) x →
      Regular m x ∧ weighted J (fun i => height (x i)) ≤ radical m x + ε * H := by
  classical
  by_contra fail
  push Not at fail
  choose δ hδ hbad using fun n : ℕ => fail (n+1) (Nat.succ_pos n)
  let a n := min 1 (δ n)
  let d (n : ℕ) : ℝ := n + 1
  have ha (n) : 0 < a n := lt_min one_pos (hδ n)
  have hd (n) : 0 < d n := by unfold d; positivity
  choose H hH P hm X hb hp hn hv using fun n =>
    hbad n (a n / d n) (div_pos (ha n) (hd n)) (max 1 (d n / a n)) (le_max_left ..)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let R (n : ℕ) := a n * H n
  have hpos (n) : 0 < H n := one_pos.trans_le ((le_max_left ..).trans (hH n))
  have hrh (n) : R n ≤ H n := mul_le_of_le_one_left (hpos n).le (min_le_left ..)
  have hdlim : Tendsto d u atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_)
      (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _))
    exact le_add_of_nonneg_right one_pos.le
  have hr : Tendsto R u atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hdlim
    rw [show R n = H n * a n from mul_comm ..]
    exact (div_le_iff₀ (ha n)).mp ((le_max_right ..).trans (hH n))
  have hh := tendsto_atTop_mono hrh hr
  have ht : DegreeTest u R X := by
    intro D _
    refine ⟨1,one_pos, ?_⟩
    filter_upwards [(eventually_ge_atTop D).filter_mono (Ultrafilter.of_le _)] with n hnd
    rw [one_mul]
    exact (hn n).weaken (hnd.trans (Nat.le_succ _))
      (mul_le_mul_of_nonneg_right (min_le_right ..) (hpos _).le)
  have hs (i j) : Tendsto (fun n => projectiveHeight (coeff (P n i j)) / R n) u (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hdlim.const_div_atTop 1) (.of_forall fun n =>
        div_nonneg (projectiveHeight_nonneg _) (mul_pos (ha _) (hpos _)).le) ?_
    refine .of_forall fun n => (div_le_div_of_nonneg_right (hp n i j)
      (mul_pos (ha n) (hpos n)).le).trans_eq ?_
    have h₁ := ha n
    have h₂ := hpos n
    have h₃ := hd n
    field_simp
  have hjoint := twoScales hh hr (.of_forall hrh)
    (fun i => ⟨C,.of_forall fun n => hb n i⟩) (independent_of_test hr ht) hs (.of_forall hm)
  obtain ⟨n,hreg,hineq⟩ := (hjoint.eventually hh he).exists
  exact (hv n hreg).not_ge hineq

end VojtaGVF.Marked

end Criterion

section Sequential
open Filter Topology
namespace VojtaGVF
open Relations Sequences

variable {ι I : Type} {l : Filter ι} {H : ι → ℝ} {X : ι → I → ℚ}

theorem Relations.DegreeTest.subsequence {κ : Type} {m : Filter κ} {σ : κ → ι}
    (h : DegreeTest l H X) (ht : Tendsto σ m l) :
    DegreeTest m (H ∘ σ) (X ∘ σ) := by
  intro D hD
  obtain ⟨δ,hδ,h⟩ := h D hD
  exact ⟨δ,hδ,ht.eventually h⟩

/-- Ordinary positive lower bounds for each degree are equivalent to
independence for every ultrafilter extending the tail filter. -/
theorem all_limits [Fintype I] (hh : Tendsto H l atTop) :
    DegreeTest l H X ↔ ∀ (u : Ultrafilter ι) (hu : (u : Filter ι) ≤ l),
      AlgebraicIndependent (k (hh.mono_left hu)) (values u X) := by
  refine ⟨fun h u hu => independent_of_test _ (fun D hD => ?_), fun h D hD => ?_⟩
  · obtain ⟨δ,hδ,ht⟩ := h D hD
    exact ⟨δ,hδ,ht.filter_mono hu⟩
  by_contra he
  obtain ⟨m,hne,hm,hfail⟩ := failure_filter hh he
  let u := Ultrafilter.of m
  have hu := (Ultrafilter.of_le m).trans hm
  obtain ⟨δ,hδ,hc⟩ := (independent_iff (hh.mono_left hu)).mp (h u hu) D hD
  obtain ⟨n,hn,hn'⟩ := (hc.and ((hfail δ hδ).filter_mono (Ultrafilter.of_le _))).exists
  exact hn' hn

namespace Marked
variable [Fintype I] [Nonempty I] {J : I → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]

/-- Ordinary-sequence estimate from the finite criterion. Neither side is
assumed to have a normalized limit. -/
theorem sequential (hh : Tendsto H l atTop) (hx : DegreeTest l H X)
    {P : ι → Marks ℚ J} (hs : ∀ᶠ n in l, Separated (P n))
    (hb : ∃ C, ∀ᶠ n in l, ∀ i, height (X n i) ≤ C * H n)
    (hp : ∀ i j, Tendsto (fun n => projectiveHeight (coeff (P n i j)) / H n) l (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in l, Regular (P n) (X n) ∧
      weighted J (fun i => height (X n i)) ≤ radical (P n) (X n) + ε * H n := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨D,hD,h⟩ := finiteCriterion J C ε he
  obtain ⟨δ,hδ,hi⟩ := hx D hD
  obtain ⟨η,hη,B,_,h'⟩ := h δ hδ
  have hm : ∀ᶠ n in l, ∀ i j, projectiveHeight (coeff (P n i j)) ≤ η * H n := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [hh.eventually (eventually_gt_atTop 0),
      (hp i j).eventually (ge_mem_nhds hη)] with n hn hn'
    exact (div_le_iff₀ hn).mp hn'
  filter_upwards [hh.eventually (eventually_ge_atTop B),hs,hC,hm,hi] with n hB h₁ h₂ h₃ h₄
  exact h' _ hB _ h₁ _ h₂ h₃ h₄

end Marked
end VojtaGVF

end Sequential
