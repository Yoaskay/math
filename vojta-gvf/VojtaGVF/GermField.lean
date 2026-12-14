module

public import VojtaGVF.Stabilization
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith

namespace VojtaGVF.Subsequence

section GermRelations
open Filter Topology MvPolynomial
open Relations

variable {I J E K : Type} [Field E] [Field K] [Algebra K E]
  {ρ : E →+* G} {H : ℕ → ℝ} {y : ℕ → I → ℚ} {x : I → E}

lemma compare_eval (hx : ∀ i, ρ (x i) = q (fun n => y n i)) {s : Finset (I →₀ ℕ)}
    {b : (I →₀ ℕ) → K} {c : ℕ → (I →₀ ℕ) → ℚ}
    (hc : ∀ d ∈ s, ρ (algebraMap K E (b d)) = q (fun n => c n d)) :
    ρ (eval₂ (algebraMap K E) x (pack s b)) = q (fun n => eval (y n) (pack s (c n))) := by
  rw [pack_map_eval,eval₂_eq_eval_map,pack_map]
  simp only [pack,map_sum,eval_monomial,Finsupp.prod,
    map_mul,map_prod,map_pow,hx]
  exact Finset.sum_congr rfl fun d hd => by rw [hc d hd]

theorem independent (hh : Tendsto H atTop atTop) (ht : DegreeTest atTop H y)
    (hx : ∀ i, ρ (x i) = q (fun n => y n i))
    (hk : ∀ a : K, Light H (ρ (algebraMap K E a))) :
    AlgebraicIndependent K x := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  obtain ⟨d,hd⟩ := MvPolynomial.support_nonempty.mpr hn
  obtain ⟨δ,hδ,hD⟩ := ht (max 1 p.totalDegree) (le_max_left ..)
  choose a ha hs using hk
  let c (n : ℕ) e := a (p.coeff e) n
  have hl := tendsto_finsetSum p.support (fun e _ => hs (p.coeff e))
  simp only [← Finset.sum_div, Finset.sum_const_zero] at hl
  have he := compare_eval (s := p.support) (b := p.coeff) (c := c) hx
    (fun e _ => (ha _).symm)
  change eval₂ (algebraMap K E) x p = 0 at hp
  rw [pack_eq (fun _ h => h),hp,map_zero] at he
  have hne := rep_ne (ha (p.coeff d)).symm
    ((map_ne_zero (algebraMap K E)).mpr (mem_support_iff.mp hd))
  obtain ⟨n,hD',hnd,hv,hb,hH⟩ := (hD.and (hne.and ((zero.mp he.symm).and
    ((hl.eventually_lt_const hδ).and (hh.eventually_gt_atTop 0))))).exists
  exact hD'.rational (c := c n) (s := p.support)
    (fun _ h => (le_totalDegree h).trans (le_max_right ..))
    ((div_lt_iff₀ hH).mp hb) ⟨d,hd,hnd⟩ hv

/-- Every selected polynomial is a genuine relation in the field, since
the finitely many coefficients cannot all vanish as germs. -/
theorem Equation.dependent [Fintype I] {D : ℕ} {p : ℕ → MvPolynomial I ℤ}
    (h : Equation H y D p) (hx : ∀ i, ρ (x i) = q (fun n => y n i))
    (hb : ∀ d : ↥(shape I D), ∃ a : K,
      ρ (algebraMap K E a) = q (fun n => ((p n).coeff d.val : ℚ))) :
    ¬AlgebraicIndependent K x := by
  classical
  choose a ha using hb
  let s := shape I D
  let b (d : I →₀ ℕ) := if hd : d ∈ s then a ⟨d,hd⟩ else 0
  let c (n : ℕ) (d : I →₀ ℕ) := ((p n).coeff d : ℚ)
  have he (d : I →₀ ℕ) (hd : d ∈ s) : ρ (algebraMap K E (b d)) = q (fun n => c n d) := by
    rw [show b d = a ⟨d,hd⟩ from dite_eq_left hd]
    exact ha _
  have hv : ∀ᶠ n in atTop, eval (y n) (pack s (c n)) = 0 := by
    filter_upwards [h.1] with n hn
    have hh := hn.2.2
    rw [eval₂_eq_eval_map,← pack_eq (support_subset_shape hn.2.1),pack_map] at hh
    exact hh
  intro hi
  have h0 : pack s b = 0 := by
    apply algebraicIndependent_iff.mp hi
    apply ρ.injective
    rw [map_zero]
    exact (compare_eval hx he).trans (zero.mpr hv)
  have hall : ∀ᶠ n in atTop, ∀ d ∈ s, (p n).coeff d = 0 := by
    refine s.eventually_all.mpr fun d hd => ?_
    have hbd : b d = 0 := by
      simpa [pack_coeff,hd] using congrArg (fun r : MvPolynomial I K => r.coeff d) h0
    have hz := he d hd
    rw [hbd,map_zero,map_zero] at hz
    exact (zero.mp hz.symm).mono fun n hn => Int.cast_eq_zero.mp hn
  obtain ⟨n,hn,hp,hd,_⟩ := (hall.and h.1).exists
  obtain ⟨d,hdd⟩ := support_nonempty.mpr hp
  exact mem_support_iff.mp hdd (hn d (support_subset_shape hd hdd))

end GermRelations

section GermField
open Filter Topology MvPolynomial
open Relations IntermediateField

variable {I J T E K : Type} [Field E] [CharZero E] {ρ : E →+* G}
  {H : ℕ → ℝ} {y : ℕ → I → ℚ} {a : I → E}

abbrev constants (c : T → E) : IntermediateField ℚ E := adjoin ℚ (Set.range c)

abbrev base (c : T → E) := algebraicClosure (constants c) E

lemma const_mem_base (c : T → E) (j : T) : c j ∈ base c :=
  (base c).algebraMap_mem (⟨c j,subset_adjoin _ _ (Set.mem_range_self j)⟩ : constants c)

lemma generated {c : T → E} (h : adjoin ℚ (Set.range a ∪ Set.range c) = ⊤) :
    adjoin (base c) (Set.range a) = ⊤ := by
  let A := adjoin (base c) (Set.range a)
  have hA : (⊤ : IntermediateField ℚ E) ≤ A.restrictScalars ℚ := by
    rw [← h]
    apply adjoin_le_iff.mpr
    rintro _ (h|⟨i,rfl⟩)
    · exact subset_adjoin (base c) (Set.range a) h
    · exact A.algebraMap_mem (⟨c i,const_mem_base c i⟩ : base c)
  exact top_unique fun x _ => hA (show x ∈ ⊤ from trivial)

/-- The finite field of constants k₀/k' of Appendix C and the finite
extension over the chosen transcendence basis. -/
structure FieldData (H : ℕ → ℝ) (ρ : E →+* G) (a : I → E) (c : T → E) (f : J → I) :
    Prop where
  fg : Algebra.EssFiniteType ℚ E
  constants_fg : Algebra.EssFiniteType ℚ (constants c)
  constants_finite : Module.Finite (constants c) (base c)
  closed : algebraicClosure (base c) E = ⊥
  small : ∀ t : base c, Light H (ρ t.val)
  full : adjoin (base c) (Set.range a) = ⊤
  basis : IsTranscendenceBasis (base c) (a ∘ f)
  finite : Module.Finite (adjoin (base c) (Set.range (a ∘ f))) E

theorem fieldData [Fintype I] [Fintype J] [Fintype T] (hh : Tendsto H atTop atTop)
    {f : J → I} (ht : DegreeTest atTop H (fun n => y n ∘ f)) {c : T → E}
    (hc : ∀ j, Light H (ρ (c j))) (ha : ∀ i, ρ (a i) = q (fun n => y n i))
    (hg : adjoin ℚ (Set.range a ∪ Set.range c) = ⊤)
    {D : I → ℕ} {p : I → ℕ → MvPolynomial (Option J) ℤ}
    (he : ∀ i, Equation H (addCoord f i y) (D i) (p i))
    (hb : ∀ i (d : ↥(shape (Option J) (D i))), ∃ j,
      ρ (c j) = q (fun n => ((p i n).coeff d.val : ℚ))) : FieldData H ρ a c f := by
  have hfg : Algebra.EssFiniteType ℚ E :=
    fg_top_iff.mp (fg_def.mpr ⟨_,(Set.finite_range a).union (Set.finite_range c), hg⟩)
  have hfg' : Algebra.EssFiniteType (constants c) E := .of_comp ℚ _ _
  have hk (t : base c) : Light H (ρ t.val) := light_closure hh hc t.property
  have hi : AlgebraicIndependent (base c) (a ∘ f) :=
    independent hh ht (fun j => ha (f j)) hk
  have hfull := generated hg
  have htb : IsTranscendenceBasis (base c) (a ∘ f) := by
    refine tb_iff.mpr ⟨hi,top_unique ?_⟩
    rw [← hfull]
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_acl.mpr
    by_contra hn
    have hd := (he i).dependent (K := base c) (x := fun j => j.elim (a i) (a ∘ f))
      (ρ := ρ) (by rintro (_|j); exact ha i; exact ha (f j)) (by
        intro d
        obtain ⟨j,hj⟩ := hb i d
        exact ⟨⟨_,const_mem_base c j⟩,hj⟩)
    exact hd (AlgebraicIndependent.option_iff.mpr
      ⟨hi, fun h => hn (isAlgebraic_adjoin_iff.mpr h)⟩)
  have hfgk : Algebra.EssFiniteType (base c) E := .of_comp (constants c) _ _
  have hfgx : Algebra.EssFiniteType (adjoin (base c) (Set.range (a ∘ f))) E :=
    .of_comp (base c) _ _
  have := htb.isAlgebraic_field
  exact ⟨hfg,essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range c)),
    finite_algebraicClosure ..,algebraicClosure.algebraicClosure_eq_bot ..,hk,hfull,htb,
    Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

lemma Equation.restrict {D : ℕ} {p : ℕ → MvPolynomial I ℤ} (h : Equation H y D p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Equation (H ∘ φ) (y ∘ φ) D (p ∘ φ) :=
  ⟨hφ.tendsto_atTop.eventually h.1,fun d => (h.2 d).comp hφ.tendsto_atTop⟩

/-- Appendix C, construction of L₀ and k₀. Only finitely many coefficient
sequences are included in the tuple that is stabilized. No growth assumption
on y is needed for this part. Empty transcendence bases are allowed. -/
theorem extract_field [Fintype I] (y : ℕ → I → ℚ) (hh : Tendsto H atTop atTop) :
    ∃ (φ : ℕ → ℕ) (E : Type) (_ : Field E) (_ : CharZero E)
      (ρ : E →+* G) (a : I → E) (J T : Type) (_ : Fintype J) (_ : Fintype T)
      (f : J → I) (c : T → E), StrictMono φ ∧ Function.Injective f ∧
      (∀ i, ρ (a i) = q (fun n => y (φ n) i)) ∧
      DegreeTest atTop (H ∘ φ) (fun n => y (φ n) ∘ f) ∧ FieldData (H ∘ φ) ρ a c f := by
  classical
  obtain ⟨J,hJ,f,φ,hφ,hf,ht,hd⟩ := extract y hh
  have hH := hh.comp hφ.tendsto_atTop
  choose D p hp using fun i => (hd i).equation hH
  let T := Σ i, ↥(shape (Option J) (D i))
  let b (n : ℕ) (t : T) := ((p t.1 n).coeff t.2.val : ℚ)
  let z (n : ℕ) := Sum.elim (y (φ n)) (b n)
  obtain ⟨ψ,hψ,hs⟩ := stable_subsequence z
  obtain ⟨E,hE,hchar,ρ,v,hv,hg⟩ := hs.realize
  let a : I → E := fun i => v (.inl i)
  let c : T → E := fun j => v (.inr j)
  have ha (i) : ρ (a i) = q (fun n => y (φ (ψ n)) i) := hv (.inl i)
  have hc (j) : Light (H ∘ (φ ∘ ψ)) (ρ (c j)) :=
    ⟨_,(hv (.inr j)).symm, ((hp j.1).2 j.2.val).comp hψ.tendsto_atTop⟩
  have heq : Set.range a ∪ Set.range c = Set.range v := by
    ext x
    constructor
    · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr j,rfl⟩
    · rintro ⟨i|j,rfl⟩
      · exact .inl ⟨i,rfl⟩
      · exact .inr ⟨j,rfl⟩
  rw [← heq] at hg
  have ht' := restrict_test (H := H ∘ φ) (y := fun n => y (φ n) ∘ f) hψ ht
  refine ⟨φ ∘ ψ,E,hE,hchar,ρ,a,J,T,hJ,inferInstance,f,c,hφ.comp hψ,hf,ha,ht',?_⟩
  refine fieldData (H := H ∘ (φ ∘ ψ)) (y := y ∘ (φ ∘ ψ)) (f := f)
    (hh.comp (hφ.comp hψ).tendsto_atTop) ht' hc ha hg
    (D := D) (p := fun i => p i ∘ ψ) (fun i => (hp i).restrict hψ) ?_
  exact fun i d => ⟨⟨i,d⟩,hv (.inr ⟨i,d⟩)⟩

namespace FieldData

variable {f : J → I} {c : T → E}

/-- No further small elements appear in L₀. A putative new constant
would enlarge the transcendence basis by one. -/
theorem small_iff (h : FieldData H ρ a c f) (hh : Tendsto H atTop atTop)
    (ht : DegreeTest atTop H (fun n => y n ∘ f)) (ha : ∀ i, ρ (a i) = q (fun n => y n i))
    (z : E) : z ∈ base c ↔ Light H (ρ z) := by
  refine ⟨fun hz => h.small ⟨z,hz⟩,fun hz => ?_⟩
  have halg : IsAlgebraic (base c) z := by
    by_contra hn
    let b (_ : Unit) := z
    have hi : AlgebraicIndependent (base c) b := (algebraicIndependent_singleton_iff ()).mpr hn
    have hj : AlgebraicIndependent (adjoin (base c) (Set.range b)) (a ∘ f) :=
      independent hh ht (fun j => ha (f j)) (fun t =>
        light_adjoin_over hh h.small (c := b) (fun _ => hz) t.property)
    have ht' := (ai_sum_iff.mp (ai_sum_comm.mp (ai_sum_iff.mpr ⟨hi,hj⟩))).2
    have := h.basis.isAlgebraic_field
    exact ht'.transcendental () (Algebra.IsAlgebraic.isAlgebraic z)
  have hmem := mem_algebraicClosure_iff.mpr halg
  rw [h.closed] at hmem
  obtain ⟨w,hw⟩ := hmem
  exact hw ▸ w.property

/-- If the original coordinates have bounded normalized height, every
element of the field does, for every representative of its germ. -/
theorem bounded (h : FieldData H ρ a c f) (hh : Tendsto H atTop atTop)
    (ha : ∀ i, ρ (a i) = q (fun n => y n i))
    (hb : ∀ i, ∃ C, ∀ᶠ n in atTop, height (y n i) ≤ C * H n) (z : E)
    {Z : ℕ → ℚ} (hZ : q Z = ρ z) : ∃ C, ∀ᶠ n in atTop, height (Z n) ≤ C * H n := by
  have hmem : z ∈ adjoin (base c) (Set.range a) := h.full.symm ▸ (show z ∈ ⊤ from trivial)
  suffices H' : ∃ g : ℕ → ℚ, ρ z = q g ∧ ∃ C, ∀ᶠ n in atTop, height (g n) ≤ C * H n by
    obtain ⟨g,hg,C,hC⟩ := H'
    exact ⟨C, (hC.and (eq.mp (hZ.trans hg))).mono fun n hn => hn.2.symm ▸ hn.1⟩
  clear hZ
  induction hmem using adjoin_induction with
  | mem _ he =>
    obtain ⟨i,rfl⟩ := he
    exact ⟨_,ha i,hb i⟩
  | algebraMap b =>
    obtain ⟨g,hg,ht⟩ := h.small b
    refine ⟨g,hg.symm,1,?_⟩
    filter_upwards [ht.eventually_lt_const one_pos,hh.eventually_gt_atTop 0] with n h₁ hn
    exact ((div_lt_iff₀ hn).mp h₁).le
  | add _ _ _ _ hu hv =>
    obtain ⟨u,hu,B,hB⟩ := hu
    obtain ⟨v,hv,C,hC⟩ := hv
    refine ⟨u+v,by rw [map_add,hu,hv,map_add],1+(B+C),?_⟩
    filter_upwards [hh.eventually (eventually_ge_atTop (Real.log 2)),hB,hC] with n hn hb hc
    rw [add_mul,add_mul,one_mul]
    exact (height_add_le ..).trans (add_le_add hn (add_le_add hb hc))
  | inv _ _ hu =>
    obtain ⟨u,hu,B,hB⟩ := hu
    exact ⟨u⁻¹,inv_rep hu,B,by simpa only [Pi.inv_apply,height_inv] using hB⟩
  | mul _ _ _ _ hu hv =>
    obtain ⟨u,hu,B,hB⟩ := hu
    obtain ⟨v,hv,C,hC⟩ := hv
    refine ⟨u*v,by rw [map_mul,hu,hv,map_mul],B+C,?_⟩
    filter_upwards [hB,hC] with n hb hc
    rw [add_mul]
    exact (height_mul_le ..).trans (add_le_add hb hc)

end FieldData

end GermField

section GermExtension
open Filter Topology Polynomial
abbrev Ω := AlgebraicClosure ℚ
abbrev Gbar := Germ (atTop : Filter ℕ) Ω

variable {F E I J T : Type} [Field E] [CharZero E] [Field F] [Algebra E F]
  [FiniteDimensional E F] {H : ℕ → ℝ} {ρ : E →+* G}

def qbar : (ℕ → Ω) →+* Gbar := Germ.coeRingHom _

lemma qbar_onto : Function.Surjective qbar := Quotient.mk_surjective

lemma qbar_eq {x y : ℕ → Ω} : qbar x = qbar y ↔ ∀ᶠ n in atTop, x n = y n := Germ.coe_eq

def includeRat : G →+* Gbar where
  toFun := Germ.map (algebraMap ℚ Ω)
  map_one' := by
    change qbar (fun _ => algebraMap ℚ Ω 1) = 1
    simp only [map_one]; exact map_one qbar
  map_zero' := by
    change qbar (fun _ => algebraMap ℚ Ω 0) = 0
    simp only [map_zero]; exact map_zero qbar
  map_add' x y := by
    induction x,y using Germ.inductionOn₂ with
    | _ x y =>
      change qbar (fun n => algebraMap ℚ Ω (x n + y n)) =
        qbar (fun n => algebraMap ℚ Ω (x n)) + qbar (fun n => algebraMap ℚ Ω (y n))
      rw [← map_add]
      exact congrArg qbar (funext fun _ => map_add _ _ _)
  map_mul' x y := by
    induction x,y using Germ.inductionOn₂ with
    | _ x y =>
      change qbar (fun n => algebraMap ℚ Ω (x n * y n)) =
        qbar (fun n => algebraMap ℚ Ω (x n)) * qbar (fun n => algebraMap ℚ Ω (y n))
      rw [← map_mul]
      exact congrArg qbar (funext fun _ => map_mul _ _ _)

open IntermediateField Module in
/-- Lift a monic germ polynomial to monic rational polynomials of the
same degree. Each chosen root generates a field of controlled degree. -/
theorem monic_root {p : Polynomial G} (hp : p.Monic) (hd : p.degree ≠ 0) :
    ∃ z : ℕ → Ω, (p.map includeRat).IsRoot (qbar z) ∧
      ∀ n, finrank ℚ (adjoin ℚ {z n}) ≤ p.natDegree := by
  have hl : p ∈ Polynomial.lifts q :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun _ => q_onto _
  obtain ⟨P,hP,hdeg,hm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  let f (n : ℕ) := Pi.evalRingHom (fun _ : ℕ => ℚ) n
  let g (n : ℕ) := Pi.evalRingHom (fun _ : ℕ => Ω) n
  let e := algebraMap ℚ Ω
  let R := RingHom.pi fun n => e.comp (f n)
  choose z hz using fun n => IsAlgClosed.exists_root ((P.map (f n)).map e)
    (by rw [(hm.map _).degree_map,hm.degree_map,hdeg]; exact hd)
  have he : (P.map R).eval z = 0 := by
    funext n
    have h := hz n
    rw [IsRoot.def, Polynomial.map_map, show e.comp (f n) = (g n).comp R from rfl,
      ← Polynomial.map_map] at h
    exact (eval_map_apply (g n) z).symm.trans h
  refine ⟨z,?_,fun n => ?_⟩
  · rw [IsRoot.def,← hP,Polynomial.map_map,show includeRat.comp q = qbar.comp R from rfl,
      ← Polynomial.map_map, eval_map_apply,he,map_zero]
  · have hev : aeval (z n) (P.map (f n)) = 0 := (eval_map e _).symm.trans (hz n)
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    refine (natDegree_le_of_dvd (minpoly.dvd ℚ _ hev) (hm.map (f n)).ne_zero).trans_eq ?_
    rw [← hP,hm.natDegree_map,hm.natDegree_map]

lemma extension_basis (F : Type) [Field F] [Algebra E F] [FiniteDimensional E F] (ρ : E →+* G) :
    ∃ (σ : F →+* Gbar) (b : PowerBasis E F) (z : ℕ → Ω),
      (∀ x : E, σ (algebraMap E F x) = includeRat (ρ x)) ∧ σ b.gen = qbar z ∧
      ∀ n, Module.finrank ℚ (IntermediateField.adjoin ℚ {z n}) ≤ Module.finrank E F := by
  let b := Field.powerBasisOfFiniteOfSeparable E F
  let e := includeRat.comp ρ
  let := e.toAlgebra
  have hm := minpoly.monic b.isIntegral_gen
  obtain ⟨z,hz,hd⟩ := monic_root (hm.map ρ)
    (by rw [hm.degree_map]; exact (minpoly.degree_pos b.isIntegral_gen).ne')
  rw [Polynomial.map_map] at hz
  have he : aeval (qbar z) (minpoly E b.gen) = 0 := (eval_map e _).symm.trans hz
  refine ⟨(b.lift _ he).toRingHom,b,z,(b.lift _ he).commutes,b.lift_gen _ he,fun n => ?_⟩
  simpa only [hm.natDegree_map,b.natDegree_minpoly,b.finrank] using hd n

lemma nonzero {σ : F →+* Gbar} {x : F} {X : ℕ → Ω}
    (h : qbar X = σ x) (hx : x ≠ 0) : ∀ᶠ n in atTop, X n ≠ 0 := by
  obtain ⟨Y,hY⟩ := qbar_onto (σ x⁻¹)
  have he : qbar (X*Y) = qbar 1 := by rw [map_mul,h,hY,← map_mul,mul_inv_cancel₀ hx,map_one,map_one]
  exact (qbar_eq.mp he).mono fun _ hn => left_ne_zero_of_mul_eq_one hn

/-- A common field Mₙ for any fixed finite list of algebraic functions.
The exceptional indices can depend on the list. -/
theorem extension (F : Type) [Field F] [Algebra E F] [FiniteDimensional E F] (ρ : E →+* G) :
    ∃ (σ : F →+* Gbar) (M : ℕ → IntermediateField ℚ Ω),
      (∀ x : E, σ (algebraMap E F x) = includeRat (ρ x)) ∧
      (∀ n, Module.Finite ℚ (M n) ∧ Module.finrank ℚ (M n) ≤ Module.finrank E F) ∧
      ∀ x : F, ∀ X, qbar X = σ x → ∀ᶠ n in atTop, X n ∈ M n := by
  obtain ⟨σ,b,z,he,hz,hd⟩ := extension_basis F ρ
  let M n := IntermediateField.adjoin ℚ {z n}
  refine ⟨σ,M,he,fun n => ⟨IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (z n)),hd n⟩,fun x X hX => ?_⟩
  suffices hv : ∃ Y, σ x = qbar Y ∧ ∀ᶠ n in atTop, Y n ∈ M n by
    obtain ⟨Y,hY,h⟩ := hv
    filter_upwards [qbar_eq.mp (hX.trans hY),h] with n hn hm
    rwa [hn]
  clear hX
  have hmem : x ∈ Algebra.adjoin E {b.gen} := b.adjoin_gen_eq_top.symm ▸ (show x ∈ ⊤ from trivial)
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨_,hz,Eventually.of_forall fun n => IntermediateField.subset_adjoin _ _ rfl⟩
  | algebraMap a =>
    obtain ⟨g,hg⟩ := q_onto (ρ a)
    refine ⟨fun n => algebraMap ℚ Ω (g n),?_,Eventually.of_forall fun n => (M n).algebraMap_mem _⟩
    rw [he,← hg]; rfl
  | add _ _ _ _ hu hv =>
    obtain ⟨u,hu,h₁⟩ := hu
    obtain ⟨v,hv,h₂⟩ := hv
    exact ⟨u+v,by rw [map_add,hu,hv,map_add],(h₁.and h₂).mono fun n hn => (M n).add_mem hn.1 hn.2⟩
  | mul _ _ _ _ hu hv =>
    obtain ⟨u,hu,h₁⟩ := hu
    obtain ⟨v,hv,h₂⟩ := hv
    exact ⟨u*v,by rw [map_mul,hu,hv,map_mul],(h₁.and h₂).mono fun n hn => (M n).mul_mem hn.1 hn.2⟩

theorem FieldData.extension_height {f : J → I} {a : I → E} {c : T → E}
    (h : FieldData H ρ a c f) (hh : Tendsto H atTop atTop)
    {y : ℕ → I → ℚ} (ha : ∀ i, ρ (a i) = q (fun n => y n i))
    (hb : ∀ i, ∃ C, ∀ᶠ n in atTop, height (y n i) ≤ C * H n)
    {σ : F →+* Gbar} (he : ∀ x : E, σ (algebraMap E F x) = includeRat (ρ x))
    (x : F) {X : ℕ → Ω} (hX : qbar X = σ x) :
    ∃ C, ∀ᶠ n in atTop, height (X n) ≤ C * H n := by
  obtain ⟨s,w,hw,hr⟩ := Sequences.root_estimate (F := fun _ => Ω) (l := atTop)
    qbar qbar_onto (fun _ he => qbar_eq.mp (he.trans (map_zero _).symm))
    σ hX (Algebra.IsAlgebraic.isAlgebraic (R := E) x)
  have H' (j) : ∃ C, ∀ᶠ n in atTop, height (w j n) ≤ C * H n := by
    obtain ⟨z,hz⟩ := hw j
    obtain ⟨g,hg⟩ := q_onto (ρ z)
    rw [he,← hg] at hz
    have hz' : qbar (w j) = qbar (fun n => algebraMap ℚ Ω (g n)) := hz
    obtain ⟨C,hC⟩ := h.bounded hh ha hb z hg
    refine ⟨C,?_⟩
    filter_upwards [qbar_eq.mp hz',hC] with n hn hC
    rwa [hn,height_map]
  choose C hC using H'
  refine ⟨1 + ∑ j ∈ s, C j,?_⟩
  filter_upwards [hr,hh.eventually (eventually_ge_atTop (Real.log 2)),
    s.eventually_all.mpr (fun j _ => hC j)] with n hn ht hw
  rw [add_mul,one_mul,Finset.sum_mul]
  exact hn.trans (add_le_add ht (Finset.sum_le_sum hw))

end GermExtension

end VojtaGVF.Subsequence
