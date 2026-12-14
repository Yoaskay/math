module

public import VojtaGVF.Avoid
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith

namespace VojtaGVF.Subsequence

section Stabilization
open Filter Topology MvPolynomial
open Relations

variable {I : Type}

abbrev G := Germ (atTop : Filter ℕ) ℚ

def q : (ℕ → ℚ) →+* G := Germ.coeRingHom _

lemma q_onto : Function.Surjective q := Quotient.mk_surjective

lemma eq {x y : ℕ → ℚ} : q x = q y ↔ ∀ᶠ n in atTop, x n = y n := Germ.coe_eq

lemma zero {x : ℕ → ℚ} : q x = 0 ↔ ∀ᶠ n in atTop, x n = 0 :=
  by rw [← map_zero q, eq]; rfl

lemma unit {x : ℕ → ℚ} : IsUnit (q x) ↔ ∀ᶠ n in atTop, x n ≠ 0 := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h.exists_right_inv
    obtain ⟨f,rfl⟩ := q_onto y
    rw [← map_mul, ← map_one q, eq] at hy
    filter_upwards [hy] with n hn
    exact left_ne_zero_of_mul_eq_one hn
  · intro h
    apply IsUnit.of_mul_eq_one (q x⁻¹)
    rw [← map_mul, ← map_one q, eq]
    exact h.mono fun n hn => mul_inv_cancel₀ hn

/-- A single subsequence decides every one of countably many yes/no tests. -/
theorem stabilize [Countable I] (P : I → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, (∀ᶠ n in atTop, P i (φ n)) ∨
      (∀ᶠ n in atTop, ¬P i (φ n)) := by
  classical
  let b (n : ℕ) (i : I) : Bool := decide (P i n)
  obtain ⟨v,φ,hφ,hb⟩ := CompactSpace.tendsto_subseq b
  refine ⟨φ,hφ,fun i => ?_⟩
  have he : ∀ᶠ n in atTop, b (φ n) i = v i :=
    (tendsto_pi_nhds.mp hb i).eventually
      ((isOpen_discrete {v i}).mem_nhds (Set.mem_singleton (v i)))
  cases hv : v i with
  | false => right; simpa [b,hv] using he
  | true => left; simpa [b,hv] using he

def Stable (z : ℕ → I → ℚ) := ∀ p : MvPolynomial I ℚ,
  (∀ᶠ n in atTop, eval (z n) p = 0) ∨ (∀ᶠ n in atTop, eval (z n) p ≠ 0)

theorem stable_subsequence [Countable I] (z : ℕ → I → ℚ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Stable (z ∘ φ) := by
  have : Countable (MvPolynomial I ℚ) := AddMonoidAlgebra.coeff_injective.countable
  exact stabilize (fun p n => eval (z n) p = 0)

def polynomial (z : ℕ → I → ℚ) : MvPolynomial I ℚ →+* G :=
  q.comp (RingHom.pi fun n => eval (z n))

lemma polynomial_X (z : ℕ → I → ℚ) (i : I) :
    polynomial z (X i) = q (fun n => z n i) := by
  apply congrArg q
  funext n
  exact eval_X _

variable {z : ℕ → I → ℚ}

theorem Stable.unit_image (hz : Stable z) {x : (polynomial z).range} (h : x ≠ 0) :
    IsUnit ((polynomial z).range.subtype x) := by
  obtain ⟨p,rfl⟩ := (polynomial z).rangeRestrict_surjective x
  rcases hz p with h₀ | h₁
  · exact (h (Subtype.ext (zero.mpr h₀))).elim
  · exact unit.mpr h₁

theorem Stable.domain (hz : Stable z) : IsDomain (polynomial z).range := by
  have : NoZeroDivisors (polynomial z).range := by
    constructor
    intro a b h
    refine or_iff_not_imp_left.mpr fun ha => Subtype.ext ?_
    exact (hz.unit_image ha).mul_right_eq_zero.mp (congrArg Subtype.val h)
  exact NoZeroDivisors.to_isDomain _

/-- The ideal of eventual polynomial relations is prime, despite the zero
divisors in the ring of *all* germs at infinity. -/
theorem Stable.prime (hz : Stable z) : (RingHom.ker (polynomial z)).IsPrime := by
  let f := (polynomial z).rangeRestrict
  have := hz.domain
  have h : RingHom.ker (polynomial z) = RingHom.ker f := by
    ext p
    rw [RingHom.mem_ker,RingHom.mem_ker]
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  rw [h]
  exact RingHom.ker_isPrime f

/-- At the eventual-equality filter nonzero *field* elements have eventually
nonzero realizations. A nonzero arbitrary germ need not have this property. -/
theorem rep_ne {K : Type} [Field K] {ρ : K →+* G} {a : K} {f : ℕ → ℚ}
    (h : ρ a = q f) (ha : a ≠ 0) : ∀ᶠ n in atTop, f n ≠ 0 :=
  unit.mp (h ▸ (isUnit_iff_ne_zero.mpr ha).map ρ)

open IntermediateField in
/-- The field is the fraction field of the image of the polynomial ring.
Every arithmetic operation on a fixed finite expression is valid eventually. -/
theorem Stable.realize (hz : Stable z) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ρ : K →+* G) (x : I → K),
      (∀ i, ρ (x i) = q (fun n => z n i)) ∧ adjoin ℚ (Set.range x) = ⊤ := by
  let A := (polynomial z).range
  have : IsDomain A := hz.domain
  let K := FractionRing A
  let f : MvPolynomial I ℚ →+* K := (algebraMap A K).comp (polynomial z).rangeRestrict
  let u : ℚ →+* K := f.comp C
  have : CharZero K := ⟨fun a b h => Nat.cast_injective (R := ℚ) (u.injective
    (by rw [map_natCast,map_natCast,h]))⟩
  have hu : ∀ y : nonZeroDivisors A, IsUnit (A.subtype y.val) :=
    fun y => hz.unit_image (nonZeroDivisors.ne_zero y.property)
  let ρ : K →+* G := IsLocalization.lift (S := K) hu
  let x (i : I) := f (X i)
  let E := adjoin ℚ (Set.range x)
  refine ⟨K, inferInstance, inferInstance, ρ, x, fun i => ?_, top_unique ?_⟩
  · exact (IsLocalization.lift_eq (S := K) hu ((polynomial z).rangeRestrict (X i))).trans
      (polynomial_X z i)
  · have h (a : A) : algebraMap A K a ∈ E := by
      obtain ⟨p,rfl⟩ := (polynomial z).rangeRestrict_surjective a
      change f p ∈ E
      induction p using MvPolynomial.induction_on with
      | C a =>
        change u a ∈ E
        rw [RingHom.ext_rat u (algebraMap ℚ K)]
        exact E.algebraMap_mem a
      | add _ _ hp hq => rw [map_add]; exact E.add_mem hp hq
      | mul_X _ i hp =>
        rw [map_mul]
        exact E.mul_mem hp (subset_adjoin _ _ (Set.mem_range_self i))
    intro y _
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A y
    exact E.div_mem (h a) (h b)

end Stabilization

section MaximalTest
open Filter Topology MvPolynomial
open Relations

variable {I J : Type} {H : ℕ → ℝ} {y : ℕ → I → ℚ}

def addCoord (f : J → I) (i : I) (y : ℕ → I → ℚ) (n : ℕ) (j : Option J) :=
  y n (j.elim i f)

lemma restrict_test {φ : ℕ → ℕ} (hφ : StrictMono φ) (h : DegreeTest atTop H y) :
    DegreeTest atTop (H ∘ φ) (y ∘ φ) := by
  intro D hD
  obtain ⟨δ,hδ,he⟩ := h D hD
  exact ⟨δ,hδ,hφ.tendsto_atTop.eventually he⟩

lemma injective_test (hh : Tendsto H atTop atTop) (h : DegreeTest atTop H y) :
    ∀ᶠ n in atTop, Function.Injective (y n) := by
  classical
  obtain ⟨δ,hδ,he⟩ := h 1 le_rfl
  filter_upwards [he,hh.eventually_gt_atTop 0] with n hn hp i j hij
  by_contra hne
  apply hn (X i - X j) (sub_ne_zero.mpr (X_injective.ne hne))
    ((totalDegree_sub _ _).trans (by simp))
  · intro d
    have h0 : 1 < Real.exp (δ * H n) := by simpa using Real.exp_lt_exp.mpr (mul_pos hδ hp)
    rw [coeff_sub,coeff_X,coeff_X]
    split_ifs <;> simp [h0,Real.exp_pos]
  · rw [eval₂_sub,eval₂_X,eval₂_X,hij,sub_self]

lemma empty_test (y : ℕ → Empty → ℚ) : DegreeTest atTop H y := by
  intro D _
  refine ⟨1,one_pos,Eventually.of_forall fun n p hp _ _ he => ?_⟩
  rw [p.eq_C_of_isEmpty, eval₂_C] at he
  have h : p.coeff 0 = 0 := Int.cast_eq_zero.mp he
  exact hp (p.eq_C_of_isEmpty.trans (by rw [h,map_zero]))

/-- On every one of the remaining coordinates a *fixed* degree suffices.
It is important not to let this degree grow along the subsequence. -/
def Drops (H : ℕ → ℝ) (z : ℕ → I → ℚ) :=
  ∃ D : ℕ, 1 ≤ D ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ¬NoRelation D (δ * H n) (z n)

lemma maximal [Fintype I] (y : ℕ → I → ℚ) (hh : Tendsto H atTop atTop) :
    ∃ (J : Type) (_ : Fintype J) (f : J → I) (φ : ℕ → ℕ), StrictMono φ ∧
      Function.Injective f ∧ DegreeTest atTop (H ∘ φ) (fun n => y (φ n) ∘ f) ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ i : I,
        ¬DegreeTest atTop (H ∘ φ ∘ ψ) (addCoord f i (y ∘ φ ∘ ψ)) := by
  classical
  let P (m : ℕ) := ∃ (J : Type) (_ : Fintype J) (f : J → I) (φ : ℕ → ℕ),
    Fintype.card J = m ∧ StrictMono φ ∧ DegreeTest atTop (H ∘ φ) (fun n => y (φ n) ∘ f)
  have h0 : P 0 := ⟨Empty,inferInstance,Empty.elim,id,Fintype.card_empty,strictMono_id,empty_test _⟩
  obtain ⟨J,hJ,f,φ,hj,hφ,ht⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card I)) h0
  have hf := (injective_test (hh.comp hφ.tendsto_atTop) ht).exists.choose_spec.of_comp
  refine ⟨J,hJ,f,φ,hφ,hf,ht,fun ψ hψ i ha => ?_⟩
  let g (j : Option J) := j.elim i f
  have hg : Function.Injective g :=
    (injective_test (hh.comp (hφ.comp hψ).tendsto_atTop)
      (y := fun n => y (φ (ψ n)) ∘ g) ha).exists.choose_spec.of_comp
  have hle := Nat.le_findGreatest (P := P) (Fintype.card_le_of_injective g hg)
    ⟨Option J,inferInstance,g,φ ∘ ψ,rfl,hφ.comp hψ,ha⟩
  rw [Fintype.card_option, ← hj] at hle
  exact Nat.not_succ_le_self _ hle

lemma drops_of_decided (hh : Tendsto H atTop atTop) (h : ¬DegreeTest atTop H y)
    (hs : ∀ D m : ℕ, (∀ᶠ n in atTop, NoRelation D (1 / (m+1:ℝ) * H n) (y n)) ∨
      (∀ᶠ n in atTop, ¬NoRelation D (1 / (m+1:ℝ) * H n) (y n))) : Drops H y := by
  obtain ⟨D,hD⟩ := not_forall.mp h
  obtain ⟨hD,hn⟩ := not_imp.mp hD
  refine ⟨D,hD,fun δ hδ => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  have hp : (0:ℝ) < 1 / (m+1:ℝ) := by positivity
  have he := (hs D m).resolve_left (fun he => hn ⟨_,hp,he⟩)
  filter_upwards [he, hh.eventually (eventually_ge_atTop 0)] with n hnf hH he
  exact hnf (he.weaken le_rfl (mul_le_mul_of_nonneg_right hm.le hH))

/-- Choose a largest passing tuple among *all* subsequences, then stabilize
the countable tests on each extension by one coordinate. This avoids
having to choose minimizers before extracting the largest tuple. -/
theorem extract [Fintype I] (y : ℕ → I → ℚ) (hh : Tendsto H atTop atTop) :
    ∃ (J : Type) (_ : Fintype J) (f : J → I) (φ : ℕ → ℕ), StrictMono φ ∧
      Function.Injective f ∧ DegreeTest atTop (H ∘ φ) (fun n => y (φ n) ∘ f) ∧
      ∀ i : I, Drops (H ∘ φ) (addCoord f i (y ∘ φ)) := by
  obtain ⟨J,hJ,f,φ,hφ,hf,ht,hmax⟩ := maximal y hh
  let r (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)
  let T (a : I × ℕ × ℕ) (n : ℕ) := NoRelation a.2.1 (r a.2.2 * H (φ n))
    (addCoord f a.1 (y ∘ φ) n)
  obtain ⟨ψ,hψ,hs⟩ := stabilize T
  have ht' := restrict_test (H := H ∘ φ) (y := fun n => y (φ n) ∘ f) hψ ht
  refine ⟨J,hJ,f,φ ∘ ψ,hφ.comp hψ,hf,ht',fun i => ?_⟩
  exact drops_of_decided (H := H ∘ φ ∘ ψ) (y := addCoord f i (y ∘ φ ∘ ψ))
    (hh.comp (hφ.comp hψ).tendsto_atTop) (hmax ψ hψ i)
    (fun D m => hs (i,D,m))

/-- An actual polynomial at every sufficiently late stage. All coefficients
are small at the original scale, with the same bound for all monomials. -/
def Equation (H : ℕ → ℝ) (y : ℕ → I → ℚ) (D : ℕ) (p : ℕ → MvPolynomial I ℤ) :=
  (∀ᶠ n in atTop, p n ≠ 0 ∧ (p n).totalDegree ≤ D ∧ eval₂ (Int.castRingHom ℚ) (y n) (p n) = 0) ∧
  ∀ d, Tendsto (fun n => height ((p n).coeff d : ℚ) / H n) atTop (𝓝 0)

theorem Drops.equation (h : Drops H y) (hh : Tendsto H atTop atTop) :
    ∃ D p, Equation H y D p := by
  obtain ⟨D,_,hD⟩ := h
  exact ⟨D,small_equation hh hD⟩

end MaximalTest

section GermHeight
open Filter Topology IntermediateField
variable {E I J : Type} [Field E] [CharZero E] {ρ : E →+* G} {H : ℕ → ℝ}

def Light (H : ℕ → ℝ) (a : G) :=
  ∃ f : ℕ → ℚ, q f = a ∧ Tendsto (fun n => height (f n) / H n) atTop (𝓝 0)

lemma light_iff {f : ℕ → ℚ} :
    Light H (q f) ↔ Tendsto (fun n => height (f n) / H n) atTop (𝓝 0) := by
  refine ⟨?_, fun h => ⟨f,rfl,h⟩⟩
  rintro ⟨g,hg,h⟩
  exact h.congr' ((eq.mp hg).mono fun n hn => by dsimp; rw [hn])

lemma light_bound (hh : Tendsto H atTop atTop) {f : ℕ → ℚ} {g : ℕ → ℝ}
    (hg : Tendsto (fun n => g n / H n) atTop (𝓝 0)) (h : ∀ᶠ n in atTop, height (f n) ≤ g n) :
    Light H (q f) := by
  apply light_iff.mpr
  have hn := hh.eventually (eventually_ge_atTop 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (hn.mono fun _ hp => div_nonneg (height_nonneg _) hp)
    ((hn.and h).mono fun _ hi => div_le_div_of_nonneg_right hi.2 hi.1)

omit [CharZero E] in
lemma inv_rep {x : E} {f : ℕ → ℚ} (h : ρ x = q f) : ρ x⁻¹ = q f⁻¹ := by
  by_cases hx : x = 0
  · rw [hx,map_zero] at h
    rw [hx,inv_zero,map_zero,eq_comm,zero]
    exact (zero.mp h.symm).mono fun n hn => by simp [hn]
  apply ((isUnit_iff_ne_zero.mpr hx).map ρ).mul_right_inj.mp
  rw [← map_mul,mul_inv_cancel₀ hx,map_one,h,← map_mul,← map_one q,eq]
  exact (rep_ne h hx).mono fun n hn => (mul_inv_cancel₀ hn).symm

omit [CharZero E] in
theorem light_adjoin_over {K : Type} [Field K] [Algebra K E]
    (hh : Tendsto H atTop atTop) (hk : ∀ b : K, Light H (ρ (algebraMap K E b))) {c : J → E}
    (hc : ∀ j, Light H (ρ (c j))) {x : E} (hx : x ∈ adjoin K (Set.range c)) :
    Light H (ρ x) := by
  induction hx using adjoin_induction with
  | mem _ he =>
    obtain ⟨j,rfl⟩ := he
    exact hc j
  | algebraMap b => exact hk b
  | add a b _ _ ha hb =>
    obtain ⟨f,hf,h₁⟩ := ha
    obtain ⟨g,hg,h₂⟩ := hb
    rw [map_add,← hf,← hg,← map_add]
    apply light_bound hh (g := fun n => Real.log 2 + (height (f n) + height (g n)))
    · simpa only [add_div,add_zero] using (hh.const_div_atTop (Real.log 2)).add (h₁.add h₂)
    · exact Eventually.of_forall fun n => height_add_le ..
  | inv _ _ h =>
    obtain ⟨f,hf,ht⟩ := h
    rw [inv_rep hf.symm,light_iff]
    simpa only [Pi.inv_apply,height_inv] using ht
  | mul a b _ _ ha hb =>
    obtain ⟨f,hf,h₁⟩ := ha
    obtain ⟨g,hg,h₂⟩ := hb
    rw [map_mul,← hf,← hg,← map_mul]
    apply light_bound hh (g := fun n => height (f n) + height (g n))
    · simpa only [add_div,add_zero] using h₁.add h₂
    · exact Eventually.of_forall fun n => height_mul_le ..

theorem light_adjoin (hh : Tendsto H atTop atTop) {c : J → E}
    (hc : ∀ j, Light H (ρ (c j))) {x : E} (hx : x ∈ adjoin ℚ (Set.range c)) :
    Light H (ρ x) := by
  refine light_adjoin_over hh (fun b => ?_) hc hx
  let d : ℚ →+* (ℕ → ℚ) := RingHom.pi fun _ => RingHom.id _
  have he := RingHom.ext_rat (ρ.comp (algebraMap ℚ E)) (q.comp d)
  exact ⟨fun _ => b, DFunLike.congr_fun he.symm b, hh.const_div_atTop _⟩

/-- The relative algebraic closure of the chosen small coefficients only
adds small elements. This argument uses ordinary eventual equality. -/
theorem light_closure (hh : Tendsto H atTop atTop) {c : J → E}
    (hc : ∀ j, Light H (ρ (c j))) {x : E}
    (hx : x ∈ algebraicClosure (adjoin ℚ (Set.range c)) E) : Light H (ρ x) := by
  obtain ⟨f,hf⟩ := q_onto (ρ x)
  obtain ⟨s,a,ha,he⟩ := Sequences.root_estimate (F := fun _ => ℚ) (l := atTop)
    q q_onto (fun _ => zero.mp) ρ hf (mem_algebraicClosure_iff.mp hx)
  have ht (j) : Tendsto (fun n => height (a j n) / H n) atTop (𝓝 0) := by
    obtain ⟨b,hb⟩ := ha j
    rw [← light_iff,hb]
    exact light_adjoin hh hc b.property
  rw [← hf]
  refine light_bound hh ?_ he
  simpa only [← Finset.sum_div, ← add_div, Finset.sum_const_zero,add_zero] using
    (hh.const_div_atTop (Real.log 2)).add (tendsto_finsetSum s (fun j _ => ht j))

end GermHeight

end VojtaGVF.Subsequence
