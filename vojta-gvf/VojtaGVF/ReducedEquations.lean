module

public import VojtaGVF.Primitive
public import Mathlib.RingTheory.Nullstellensatz
import VojtaGVF.Normalization
public import VojtaGVF.LinearSystem
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Core

/-!
# Changing a homogeneous presentation
For equations over a small field, the primitive count depends only on the
reduced projective zero set. We work on the normalized affine chart picked
by each absolute value, so changes supported at the origin are harmless.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MvPolynomial
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical

namespace VojtaGVF.Projective
open Joint Adelic LinearSystem IsLocalRing OAI.NumberTheory.Transcendence.Gauss

variable {M E A J R : Type} [Field M] [Field E] [Algebra M E] [Fintype A]
  {x : A → E} {v : AbsoluteValue E ℝ}

lemma eval_div (x : A → E) (c : E) {p : MvPolynomial A E} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    eval (fun i => x i / c) p = eval x p / c ^ d := by
  rw [MvPolynomial.eval_eq',MvPolynomial.eval_eq',Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h : (∑ i, m i) = d := by
    rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hm)
  simp_rw [div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,h,mul_div_assoc]

/-- A single point over a single residue field works for every homogeneous
equation over M. A coordinate of maximal norm becomes 1. -/
theorem reduce_all (hx : x ≠ 0) (hv : IsNonarchimedean v) (hM : BoundedScalars M v) :
    ∃ (D : Type) (_ : Field D) (f : M →+* D) (z : A → D), z ≠ 0 ∧
      ∀ (p : MvPolynomial A M) (d : ℕ), p.IsHomogeneous d →
        (eval₂ f z p = 0 ↔ v (eval x (p.map (algebraMap M E))) < normMax v x ^ d) := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp hx
  let : Nonempty A := ⟨i⟩
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := fun i => v (x i))
  change v (x k) = normMax v x at hk
  have hk' : 0 < v (x k) := hk.symm ▸ pos v hx
  let O := (toValuation v hv).valuationSubring
  let g : M →+* O := (algebraMap M E).codRestrict O hM
  let y : A → O := fun i => ⟨x i / x k, show v (x i / x k) ≤ 1 from by
    rw [map_div₀,div_le_one hk',hk]
    exact le_ciSup (Set.finite_range (fun j => v (x j))).bddAbove i⟩
  refine ⟨ResidueField O,inferInstance,(residue O).comp g,fun i => residue _ (y i),?_,?_⟩
  · have hy : y k = 1 := Subtype.ext (div_self ((v.pos_iff).mp hk'))
    exact Function.ne_iff.mpr ⟨k,by simp [hy]⟩
  intro p d hp
  have he : O.subtype (eval₂Hom g y p) = eval x (p.map (algebraMap M E)) / x k ^ d := by
    rw [map_eval₂Hom,← eval_div x (x k) (hp.map _),eval_map]
    rfl
  change eval₂Hom ((residue O).comp g) (fun i => residue O (y i)) p = 0 ↔ _
  rw [← map_eval₂Hom, ← not_ne_iff, residue_ne_zero_iff_isUnit]
  rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change v (O.subtype (eval₂Hom g y p)) < 1 ↔ _
  rw [he, map_div₀, map_pow, div_lt_one (pow_pos hk' d),hk]

variable (E) in
def extendForms (P : J → MvPolynomial A M) (j : J) : MvPolynomial A E :=
  (P j).map (algebraMap M E)

variable {P : J → MvPolynomial A M} {d : J → ℕ}

lemma coeffs_ne {x : A → E} {P : J → MvPolynomial A E} {j : J} (h : eval x (P j) ≠ 0) :
    coeffs P j ≠ 0 := by
  intro hz
  rw [← value, evaluate,hz] at h
  simp at h

lemma primitive_size (hM : BoundedScalars M v) {j : J}
    (hj : eval x (extendForms E P j) ≠ 0) :
    normMax v (coeffs (extendForms E P) j) = 1 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp (coeffs_ne hj)
  let : Nonempty (terms (extendForms E P) j) := ⟨b⟩
  refine le_antisymm (ciSup_le fun k => ?_) ((le_ciSup
    (Set.finite_range (fun i => v (coeffs (extendForms E P) j i))).bddAbove b).trans' ?_)
  · simp only [coeffs,extendForms,coeff_map]
    exact hM _
  have hu : v ((coeffs (extendForms E P) j b)⁻¹) ≤ 1 := by
    simp only [coeffs,extendForms,coeff_map,← map_inv₀]
    exact hM _
  rw [map_inv₀, inv_le_one₀ (v.pos hb)] at hu
  exact hu

variable [Fintype J]

/-- Positivity has a geometric description even if some of the
equations vanish at x. -/
theorem weil_pos (hx : x ≠ 0) (hM : BoundedScalars M v)
    (hn : ∃ j, eval x (extendForms E P j) ≠ 0) :
    0 < weil (extendForms E P) d x hn v ↔
      ∀ j, v (eval x (extendForms E P j)) < normMax v x ^ d j := by
  let S := extendForms E P
  let p (j : J) := eval x (S j) ≠ 0
  let : Nonempty (Subtype p) := Set.nonempty_coe_sort.mpr hn
  have hr := reduces_iff (B := fun j : Subtype p => terms S j) v
    (fun j : Subtype p => d j) hx (a := fun j => coeffs S j) (fun j => coeffs_ne j.prop)
    (y := fun j => eval x (S j)) (fun j => j.prop)
  refine hr.symm.trans ?_
  unfold reduces
  constructor
  · intro h j
    by_cases hj : eval x (S j) ≠ 0
    · have he := h ⟨j,hj⟩
      change v (eval x (S j)) < normMax v (coeffs S j) * normMax v x ^ d j at he
      rw [primitive_size hM hj,one_mul] at he
      exact he
    rw [show eval x (extendForms E P j) = 0 from of_not_not hj,map_zero]
    exact pow_pos (pos v hx) _
  · intro h j
    rw [primitive_size hM j.prop, one_mul]
    exact h j

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u F}
  (L : ArithmeticLimit u H F φ)

theorem weil_test (P : J → MvPolynomial A E) (d : J → ℕ) (hx : x ≠ 0)
    (hn : ∃ j, eval x (P j) ≠ 0) :
    ∃ g, Test L g (fun v => weil P d x hn (L.G.abs v)) := by
  let p (j : J) := eval x (P j) ≠ 0
  let : Nonempty (Subtype p) := Set.nonempty_coe_sort.mpr hn
  have ht := Test.sup fun j : Subtype p =>
    (((logMaxTest L (coeffs_ne j.prop)
      (X := fun t => (φ (coeffs P j t)).rep) (fun t => Ultrafield.mk_rep _)).add
        ((logMaxTest L hx (X := fun i => (φ (x i)).rep) (fun i => Ultrafield.mk_rep _)).mul_nat
        (d j))).sub (Test.log L (Ultrafield.mk_rep (φ (eval x (P j)))))).neg
  exact ⟨_,ht.neg⟩

theorem continuous_weil [Countable E] (A' : System u H φ) (P : J → MvPolynomial A E) (d : J → ℕ)
    (hx : x ≠ 0) (hn : ∃ j, eval x (P j) ≠ 0) :
    Continuous (fun v => weil P d x hn (A'.abs v)) ∧
    Continuous (fun v => cutoff (weil P d x hn (A'.abs v)) (gap A'.asLimit v)) := by
  obtain ⟨g,hg⟩ := weil_test A'.asLimit P d hx hn
  exact ⟨A'.D.continuous_of_limits (d := g) hg.lim,
    A'.D.continuous_of_limits (d := fun z => once z.2 (g z)) hg.truncated.lim⟩

/-- Equality of the reduced projective loci, tested on field-valued
points. It is enough to test *nonzero* tuples. -/
def SameLocus (P : J → MvPolynomial A M) (Q : R → MvPolynomial A M) : Prop :=
  ∀ (D : Type) [Field D] (f : M →+* D) (z : A → D), z ≠ 0 →
    ((∀ j, eval₂ f z (P j) = 0) ↔ ∀ i, eval₂ f z (Q i) = 0)

variable [Fintype R] {Q : R → MvPolynomial A M} {e : R → ℕ}

omit [Fintype J] in
private lemma projective_transfer (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]
    {q : MvPolynomial A M}
    (h : ∀ z : A → Ω, z ≠ 0 → (∀ j, aeval z (P j) = 0) → aeval z q = 0)
    (z : A → E) (hz : z ≠ 0) (hp : ∀ j, aeval z (P j) = 0) : aeval z q = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  let I := Ideal.span (Set.range P)
  have ht : X i * q ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω),mem_vanishingIdeal_iff]
    intro w hw
    rw [map_mul,aeval_X]
    by_cases hw' : w = 0
    · rw [hw', Pi.zero_apply, zero_mul]
    rw [h w hw' (fun j => hw _ (Ideal.subset_span (Set.mem_range_self j))),mul_zero]
  have hv : z ∈ zeroLocus E I := by
    unfold I
    rw [zeroLocus_span]
    exact fun _ ⟨j,hj⟩ => hj ▸ hp j
  have he := mem_vanishingIdeal_iff.mp (radical_le_vanishingIdeal_zeroLocus I ht) z hv
  rw [map_mul,aeval_X] at he
  exact (mul_eq_zero.mp he).resolve_left hi

omit [Fintype J] [Fintype R] in
/-- It is enough to test the two loci over one algebraically closed
extension, for example an algebraic closure of M. To allow different
behaviour at the origin, apply the Nullstellensatz to Xᵢ times each
equation, using an i for which the given coordinate is nonzero. -/
theorem sameLocus_iff (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] :
    SameLocus P Q ↔ ∀ z : A → Ω, z ≠ 0 →
      ((∀ j, aeval z (P j) = 0) ↔ ∀ j, aeval z (Q j) = 0) := by
  refine ⟨fun h => h Ω (algebraMap M Ω),?_⟩
  intro h D _ f z hz
  let := f.toAlgebra
  exact ⟨fun hp j => projective_transfer (P := P) (q := Q j) Ω
      (fun w hw hP => (h w hw).mp hP j) z hz hp,
    fun hq j => projective_transfer (P := Q) (q := P j) Ω
      (fun w hw hQ => (h w hw).mpr hQ j) z hz hq⟩

theorem SameLocus.positive (h : SameLocus P Q)
    (hd : ∀ j, (P j).IsHomogeneous (d j)) (he : ∀ j, (Q j).IsHomogeneous (e j))
    (hx : x ≠ 0) (hv : IsNonarchimedean v) (hM : BoundedScalars M v)
    (hp : ∃ j, eval x (extendForms E P j) ≠ 0) (hq : ∃ j, eval x (extendForms E Q j) ≠ 0) :
    0 < weil (extendForms E P) d x hp v ↔ 0 < weil (extendForms E Q) e x hq v := by
  obtain ⟨D,_,f,z,hz,hr⟩ := reduce_all hx hv hM
  rw [weil_pos hx hM, weil_pos hx hM]
  exact (forall_congr' (fun j => hr _ _ (hd j))).symm.trans <|
    (h D f z hz).trans <| forall_congr' (fun j => hr _ _ (he j))

/-- On the degeneration fibre the two cutoff densities agree almost everywhere. The small field is allowed to move. -/
theorem SameLocus.ae [Countable E] (h : SameLocus P Q)
    (hd : ∀ j, (P j).IsHomogeneous (d j)) (he : ∀ j, (Q j).IsHomogeneous (e j))
    (hx : x ≠ 0) (A' : System u H φ) (hM : SmallBase M A')
    (hp : ∃ j, eval x (extendForms E P j) ≠ 0) (hq : ∃ j, eval x (extendForms E Q j) ≠ 0) :
    ∀ᵐ v ∂A'.D.μ, cutoff (weil (extendForms E P) d x hp (A'.abs v)) (gap A'.asLimit v) =
      cutoff (weil (extendForms E Q) e x hq (A'.abs v)) (gap A'.asLimit v) := by
  obtain ⟨_,tp⟩ := weil_test A'.asLimit _ d hx hp
  obtain ⟨_,tq⟩ := weil_test A'.asLimit _ e hx hq
  filter_upwards [ae_scalars A' hM] with v hv
  exact (tp.cut_eq v).trans ((if_congr (h.positive hd he hx (A'.nonarch v) hv hp hq)
    rfl rfl).trans (tq.cut_eq v).symm)

/-- Equality almost everywhere at the limit forces the *absolute*
discrepancy of the discrete observables to have negligible total weight. -/
lemma difference {a b : Site F → ℝ} {l m : L.V → ℝ}
    (ha : Test L a l) (hb : Test L b m) (h : l =ᵐ[L.G.μ] m) :
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight * |a ⟨i,w⟩ - b ⟨i,w⟩|) / H i) u
      (𝓝 0) := by
  have ht := ((ha.sub hb).max (ha.sub hb).neg).integral.2
  have he : (fun y => max (l y - m y) (-(l y - m y))) =ᵐ[L.G.μ] (fun _ => 0) :=
    h.mono fun v hv => by simp [hv]
  rw [integral_congr_ae he, integral_zero] at ht
  simpa only [abs_eq_max_neg] using ht

set_option maxHeartbeats 270000 in
/-- The symmetric difference of the sets of finite places of contact
has weight o(H). The two presentations, the chosen representatives of
the point and the representatives of the coefficients can all change. -/
theorem SameLocus.discrepancy [Countable E] (h : SameLocus P Q)
    (hd : ∀ j, (P j).IsHomogeneous (d j)) (he : ∀ j, (Q j).IsHomogeneous (e j))
    (hx : x ≠ 0) (A' : System u H φ) (hM : SmallBase M A')
    (hp : ∃ j, eval x (extendForms E P j) ≠ 0)
    {X Y : A → ∀ i, F i}
    {C : ∀ j, terms (extendForms E P) j → ∀ i, F i}
    {D : ∀ j, terms (extendForms E Q) j → ∀ i, F i}
    (hX : ∀ t, Ultrafield.mk (X t) = φ (x t)) (hY : ∀ t, Ultrafield.mk (Y t) = φ (x t))
    (hC : ∀ j t, Ultrafield.mk (C j t) = φ (coeffs (extendForms E P) j t))
    (hD : ∀ j t, Ultrafield.mk (D j t) = φ (coeffs (extendForms E Q) j t)) :
    Tendsto (fun i => (∑ᶠ w : Place (F i), w.weight *
      |primitiveCount w (exps (extendForms E P)) (fun t => X t i) (fun j t => C j t i) -
       primitiveCount w (exps (extendForms E Q)) (fun t => Y t i) (fun j t => D j t i)|) /
         H i) u (𝓝 0) := by
  have hq : ∃ j, eval x (extendForms E Q j) ≠ 0 := by
    obtain ⟨i,hi⟩ := hp
    by_contra! hq
    apply hi
    simp only [extendForms,eval_map] at hq ⊢
    exact (h E (algebraMap M E) x hx).mpr hq i
  have tp := (homogeneous_test _ A'.asLimit d (fun j => (hd j).map _) hx hp hX hC).2
  have tq := (homogeneous_test _ A'.asLimit e (fun j => (he j).map _) hx hq hY hD).2
  have ef : (fun v => cutoff (weil (extendForms E P) d x hp (A'.asLimit.G.abs v)) (gap A'.asLimit v))
      =ᵐ[A'.asLimit.G.μ]
      (fun v => cutoff (weil (extendForms E Q) e x hq (A'.asLimit.G.abs v)) (gap A'.asLimit v)) :=
    h.ae hd he hx A' hM hp hq
  have ht := difference _ tp tq ef
  exact ht

end VojtaGVF.Projective
