module

public import VojtaGVF.Interpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.AdjoinCoordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Polynomial
open Function (update update_self update_of_ne)
open OAI.NumberTheory.Vojta.Unbounded.Switch
open OAI.NumberTheory.Vojta.Unbounded.Switch renaming extend → tuple

namespace VojtaGVF.Bonus
variable {K : Type} [Field K]

/-- A regular rational germ on the parameter line. We use the cofinite
filter, including on countable fields, and check the actual values
at finite endpoints too. -/
structure At (z : Option K) (f : K → K) (x : K) : Prop where
  value : ∀ t, z = some t → f t = x
  presentation : ∃ p q : K[X], p.eval 0 = x ∧ q.eval 0 = 1 ∧
    ∀ᶠ t in cofinite, f t * q.eval (coord z t) = p.eval (coord z t)

namespace At
variable {z : Option K} {f g : K → K} {x y : K}

lemma weak (h : At z f x) : Specializes z f x := by
  obtain ⟨p,q,hp,hq,he⟩ := h.presentation
  exact ⟨p,q,hp,hq,he.filter_mono (fun _ h =>
    mem_cocountable.mpr (mem_cofinite.mp h).countable)⟩

lemma const (x : K) : At z (fun _ => x) x := ⟨fun _ _ => rfl,C x,1,by simp⟩

lemma here (t : K) : At (some t) (fun u => u) t :=
  ⟨fun _ h => (Option.some.inj h).symm,X + C t,1,by simp [coord]⟩

lemma recip : At none (fun t : K => t⁻¹) 0 :=
  ⟨fun _ h => (nomatch h),X,1,by simp [coord]⟩

lemma infinity (h : At (none : Option K) f x) (he : ∀ t ≠ 0, f t = g t) : At none g x := by
  obtain ⟨p,q,hp,hq,h⟩ := h.presentation
  refine ⟨fun _ h => (nomatch h),p,q,hp,hq,?_⟩
  filter_upwards [h,eventually_cofinite_ne (0 : K)] with t ht hn
  rw [← he t hn,ht]

lemma add (a : At z f x) (b : At z g y) : At z (fun t => f t + g t) (x + y) := by
  obtain ⟨p,q,hp,hq,h⟩ := a.presentation
  obtain ⟨r,s,hr,hs,h'⟩ := b.presentation
  refine ⟨fun t e => congrArg₂ (· + ·) (a.value t e) (b.value t e),
    p*s+r*q,q*s,by simp [hp,hr,hq,hs],by simp [hq,hs],?_⟩
  filter_upwards [h,h'] with t ht ht'
  rw [eval_add,eval_mul,eval_mul,eval_mul,← ht,← ht']
  ring

lemma mul (a : At z f x) (b : At z g y) : At z (fun t => f t * g t) (x * y) := by
  obtain ⟨p,q,hp,hq,h⟩ := a.presentation
  obtain ⟨r,s,hr,hs,h'⟩ := b.presentation
  refine ⟨fun t e => congrArg₂ (· * ·) (a.value t e) (b.value t e),
    p*r,q*s,by simp [hp,hr],by simp [hq,hs],?_⟩
  filter_upwards [h,h'] with t ht ht'
  rw [eval_mul,eval_mul,← ht,← ht',mul_mul_mul_comm]

lemma sub (a : At z f x) (b : At z g y) : At z (fun t => f t - g t) (x - y) := by
  simpa [sub_eq_add_neg] using a.add ((At.const (-1)).mul b)

lemma inv (h : At z f x) (hx : x ≠ 0) : At z (fun t => (f t)⁻¹) x⁻¹ := by
  obtain ⟨p,q,hp,hq,he⟩ := h.presentation
  have hi : Function.Injective (coord z) := by
    cases z with
    | none => exact inv_injective
    | some _ => exact fun _ _ e => sub_left_inj.mp e
  have hn : ∀ᶠ t in cofinite, p.eval (coord z t) ≠ 0 := by
    apply eventually_cofinite.mpr
    exact ((finite_setOfPred_isRoot (show p ≠ 0 by intro e; simp [e,hx.symm] at hp)).preimage
      hi.injOn).subset fun t h => not_not.mp h
  refine ⟨fun t e => congrArg Inv.inv (h.value t e),
    q*C x⁻¹,p*C x⁻¹,by simp [hq],by simp [hp,hx],?_⟩
  filter_upwards [he,hn] with t ht hne
  have hn := left_ne_zero_of_mul (ht.trans_ne hne)
  rw [eval_mul,eval_mul,← ht,mul_assoc,inv_mul_cancel_left₀ hn]

lemma div (a : At z f x) (b : At z g y) (hy : y ≠ 0) :
    At z (fun t => f t / g t) (x / y) := by
  simpa only [div_eq_mul_inv] using a.mul (b.inv hy)

lemma pow (a : At z f x) (n : ℕ) : At z (fun t => f t ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using (At.const (z := z) (1 : K))
  | succ n ih => simpa only [pow_succ] using ih.mul a

end At

def Ends (a : Bool) (f : K → K) (x y : K) : Prop :=
  At (some 0) f x ∧ At (some 1) f y ∧ At none f (if a then y else x)

lemma Ends.weak {a : Bool} {f : K → K} {x y : K} (h : Ends a f x y) :
    Endpoints a f x y := ⟨h.1.weak,h.2.1.weak,h.2.2.weak⟩

variable [CharZero K]

/-- Values 0, 1, a at the three endpoints, for the OAI choice of
denominator. This also gives regularity at the generic endpoints for
a countable field. -/
lemma blend_ends (a : Bool) (u v : K) :
    Ends a (fun t => blend (if a then 2 else 1) t u v) u v := by
  let k := if a then 2 else 1
  let r (t : K) := t ^ k / (t - 2) ^ 2
  have hk : k ≠ 0 := by unfold k; split <;> decide
  have here (t : K) (h : t - 2 ≠ 0) : At (some t) r (r t) :=
    ((At.here t).pow k).div (((At.here t).sub (At.const _)).pow 2) (pow_ne_zero _ h)
  have h₀ : At (some 0) r 0 := by simpa [r,zero_pow hk] using here 0 (by norm_num)
  have h₁ : At (some 1) r 1 := by
    simpa [r,show (1 : K) - 2 = -1 by ring] using here 1 (by norm_num)
  have hn : At (none : Option K) r (if a then 1 else 0) := by
    have hs := ((((At.const (1:K)).sub ((At.const 2).mul At.recip)).pow 2).inv
      (by simp))
    simp only [mul_zero,sub_zero,one_pow,inv_one] at hs
    cases a
    · have ht := hs.mul At.recip
      rw [mul_zero] at ht
      apply ht.infinity
      intro t ht
      simp only [r,k,Bool.false_eq_true,ite_false,pow_one]
      rw [show (1:K) - 2 * t⁻¹ = (t-2)/t by field_simp,
        div_pow,inv_div,div_mul_eq_mul_div,pow_two,mul_assoc,mul_inv_cancel₀ ht,mul_one]
    · apply hs.infinity
      intro t ht
      simp only [r,k,ite_true]
      rw [show (1:K) - 2 * t⁻¹ = (t-2)/t by field_simp,div_pow,inv_div]
  have hr {z b} (h : At z r b) :
      At z (fun t => blend k t u v) (u + b * (v-u)) :=
    (At.const u).add (h.mul (At.const _))
  exact ⟨by simpa [k] using hr h₀,by simpa [k] using hr h₁,by
    have h := hr hn
    cases a <;> simpa [k] using h⟩

namespace Change

lemma split_ends (a : Bool) : Ends a (multiplier (K := K) a) 1 (-1) := by
  have ratio (c d : ℚ) (z : K) (h : z - d ≠ 0) :
      At (some z) (fun t => (t-c)/(t-d)) ((z-c)/(z-d)) :=
    ((At.here z).sub (At.const _)).div ((At.here z).sub (At.const _)) h
  have num (c : ℚ) : At none (fun t : K => 1 - c * t⁻¹) 1 := by
    simpa using (At.const (1:K)).sub ((At.const (c:K)).mul At.recip)
  have inf (c d : ℚ) : At none (fun t : K => (t-c)/(t-d)) 1 := by
    have h := (num c).div (num d) one_ne_zero
    rw [div_one] at h
    apply h.infinity
    intro t ht
    rw [show (1:K) - c * t⁻¹ = (t-c)/t by field_simp,
        show (1:K) - d * t⁻¹ = (t-d)/t by field_simp,div_div_div_cancel_right₀ ht]
  cases a
  · have here (t : K) (h : t = 0 ∨ t = 1) : At (some t) (multiplier false) (multiplier false t) :=
      (ratio (-2) 2 t (by rcases h with rfl|rfl <;> norm_num)).mul
        (ratio (1/2) (-1/2) t (by rcases h with rfl|rfl <;> norm_num))
    refine ⟨?_,?_,?_⟩
    · have h := here 0 (Or.inl rfl)
      norm_num [multiplier] at h ⊢
      exact h
    · have h := here 1 (Or.inr rfl)
      norm_num [multiplier] at h ⊢
      exact h
    · unfold multiplier
      simpa using (inf (-2) 2).mul (inf (1/2) (-1/2))
  · have here (t : K) (h : t = 0 ∨ t = 1) : At (some t) (multiplier true) (multiplier true t) := by
      unfold multiplier
      simpa using (At.const (-1:K)).mul
        ((ratio 3 (-1) t (by rcases h with rfl|rfl <;> norm_num)).mul
          (ratio (1/2) (3/2) t (by rcases h with rfl|rfl <;> norm_num)))
    refine ⟨?_,?_,?_⟩
    · have h := here 0 (Or.inl rfl)
      norm_num [multiplier] at h ⊢
      exact h
    · have h := here 1 (Or.inr rfl)
      norm_num [multiplier] at h ⊢
      exact h
    · unfold multiplier
      simpa using (At.const (-1:K)).mul ((inf 3 (-1)).mul (inf (1/2) (3/2)))

end Change

variable {I M : Type} [Field M] [Algebra M K] [Fintype I] [DecidableEq I]
  {x : I → K} {i : I}

/-- The three elementary transformations of §4 over M. -/
inductive Generator (M : Type) [Field M] [Algebra M K] (x : I → K) :
    (I → K) → K → ℕ → Prop
  | similarity (i : I) (e c : M) (hc : c ≠ 0) :
      Generator M x (update x i (homothety e c (x i))) (algebraMap M K c) 1
  | change (i : I) (s : Finset I) (hi : i ∉ s) :
      Generator M x (fun k => if k = i then (x i)⁻¹
        else if k ∈ s then x k / x i else x k) (-1 / (x i) ^ (2 + s.card)) 1
  | monic (i : I) (p : K[X]) (hm : p.Monic) (hd : 2 ≤ p.natDegree)
      (hc : ∀ k, p.coeff k ∈ rest M x i) :
      Generator M x (update x i (p.eval (x i))) (p.derivative.eval (x i)) p.natDegree

/-- One family works at all generic parameters. The input field can be
taken to be the rational function field in x and t over M. See
`Valid.bonus` for the finite helper list and the exceptional primes. -/
def Interpolates (M : Type) [Field M] [Algebra M K] (x z : I → K) (d : K) (n : ℕ) : Prop :=
  ∀ a : Bool, ∃ (Y : K → I → K) (Δ : K → K),
    (∀ i, Ends a (fun t => Y t i) (x i) (z i)) ∧ Ends a Δ 1 d ∧
    ∀ (t : K) (hx : IsTranscendenceBasis M (tuple x t)), Valid hx (tuple (Y t) t) (Δ t) n

omit [Fintype I] in
private lemma coords (a : Bool) (v : K) (x : I → K) (i l : I) :
    Ends a (fun t => update x i (blend (if a then 2 else 1) t (x i) v) l)
      (x l) (update x i v l) := by
  by_cases h : l = i
  · subst l
    simpa using blend_ends a (x i) v
  simp only [update_of_ne h,Ends,ite_self]
  exact ⟨.const _,.const _,.const _⟩

namespace Change

omit [Fintype I] [CharZero K] in
private lemma specialize (x : I → K) (i : I) (s : Finset I) (a : Bool) {z : Option K} {b : K}
    (hb : At z (multiplier a) b) (hd : denominator b (x i) ≠ 0) :
    (∀ k, At z (fun t => chart x i s (multiplier a t) k) (chart x i s b k)) ∧
    At z (fun t => jacobian (x i) s (multiplier a t)) (jacobian (x i) s b) := by
  have hl : At z (fun t => denominator (multiplier a t) (x i)) (denominator b (x i)) :=
    (At.const _).add (((At.const _).mul ((At.const _).sub hb)).mul (At.const _))
  constructor
  · intro k
    by_cases hi : k = i
    · simp only [chart,ite_eq_left hi]
      exact (At.const _).add ((hb.mul (At.const _)).div hl hd)
    simp only [chart,ite_eq_right hi]
    by_cases hk : k ∈ s
    · simp only [ite_eq_left hk]
      exact (hl.inv hd).mul (At.const _)
    simp only [ite_eq_right hk]
    exact At.const _
  exact (hb.div (hl.pow 2) (pow_ne_zero _ hd)).mul ((hl.inv hd).pow _)

private lemma interpolate (i : I) (s : Finset I) (hi : i ∉ s) (hx : x i ≠ 0)
    [CharZero M] :
    Interpolates M x (fun k => if k = i then (x i)⁻¹
        else if k ∈ s then x k / x i else x k) (-1 / (x i) ^ (2 + s.card)) 1 := by
  intro a
  obtain ⟨h₀,h₁,hinf⟩ := split_ends (K := K) a
  have hL : denominator 1 (x i) = 1 := by simp [denominator]
  have hL' : denominator (-1) (x i) = x i := by norm_num [denominator]
  have hd₀ : denominator 1 (x i) ≠ 0 := hL.trans_ne one_ne_zero
  have hd₁ : denominator (-1) (x i) ≠ 0 := hL'.trans_ne hx
  have he (k) : chart x i s 1 k = x k := by
    by_cases h : k = i <;> simp [chart,h,hL]
  have hj : jacobian (x i) s 1 = 1 := by simp [jacobian,hL]
  obtain ⟨hu,ho,hΔ⟩ := at_minus hx s
  have he' (k) : chart x i s (-1) k =
      if k = i then (x i)⁻¹ else if k ∈ s then x k / x i else x k := by
    by_cases h : k = i
    · subst k; rwa [ite_eq_left rfl]
    rw [ite_eq_right h]
    exact ho _ h
  have e₀ := specialize x i s a h₀ hd₀
  have e₁ := specialize x i s a h₁ hd₁
  have einf := specialize x i s a hinf (by split; exact hd₁; exact hd₀)
  refine ⟨fun t => chart x i s (multiplier a t), fun t => jacobian (x i) s (multiplier a t),
    fun k => ⟨by simpa only [he k] using e₀.1 k,by simpa only [he' k] using e₁.1 k,?_⟩,
    ⟨hj ▸ e₀.2,hΔ ▸ e₁.2,?_⟩,fun t ht => valid ht a s hi⟩
  · cases a <;> simpa only [Bool.false_eq_true,ite_false,ite_true,he,he'] using einf.1 k
  · cases a <;> simpa only [Bool.false_eq_true,ite_false,ite_true,hj,hΔ] using einf.2

end Change

/-- Lemma 4.2. The exceptional coefficient cost and full rational-prime
gain are obtained from the final field of `Interpolates` by `Valid.bonus`. -/
theorem interpolate [CharZero M] {z : I → K} {d : K} {n : ℕ}
    (hx : AlgebraicIndependent M x) (h : Generator M x z d n) :
    Interpolates M x z d n := by
  cases h with
  | change i s hi => exact Change.interpolate i s hi (hx.ne_zero i)
  | similarity i e c hc =>
    intro a
    let k := if a then 2 else 1
    refine ⟨fun t => update x i (blend k t (x i) (homothety e c (x i))),
      fun t => blend k t 1 (algebraMap M K c),
      coords _ _ _ _, blend_ends _ _ _,fun t ht => ?_⟩
    rw [extend_update]
    exact similarity ht (i := some i) (j := none) (by simp) k e c hc
  | monic i p hp hn hc =>
    intro a
    let k := if a then 2 else 1
    refine ⟨fun t => update x i (blend k t (x i) (p.eval (x i))),
      fun t => blend k t 1 (p.derivative.eval (x i)),
      coords _ _ _ _,blend_ends _ _ _,fun t ht => ?_⟩
    rw [extend_update]
    apply monic ht (i := some i) (j := none) (by simp) k p hp hn
    intro l
    refine Algebra.adjoin_mono ?_ (hc l)
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨some b,mt Option.some.inj hb,rfl⟩

end VojtaGVF.Bonus
