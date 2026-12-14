module

public import VojtaGVF.TameRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Filter Topology Module IsLocalRing
open OAI.NumberTheory.Transcendence.Arith

namespace VojtaGVF.Tame
open Descent

variable {K : Type} [Field K] [NumberField K] (w : FinPlace K)

section TameSymbol
local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

local notation "π" => parameter w
local notation "t" => r π

local notation "u" => part w

variable {C : Type} [CommRing C]

/-- A logarithmic derivative with a specified map on integral elements.
We allow a larger target ring to compare different places. -/
structure Symbol (f : R →+* C) (l : K → C) : Prop where
  zero : l 0 = 0
  mul {x y} : x ≠ 0 → y ≠ 0 → l (x*y) = l x + l y
  add (x y : R) : f (x+y) * l (x.val + y.val) = f x * l x.val + f y * l y.val

variable (hp : w.e < w.resPrime.val)

local notation "D" => EulerDerivation.D (differential w hp)

/-- π d/dπ on logarithmic coordinates, using the unit part of x. -/
def raw (x : K) : B := ord w x + D (r (u x)) * r (u x⁻¹)

lemma red_unit {x : K} (hx : x ≠ 0) : r (u x) * r (u x⁻¹) = 1 := by
  rw [← map_mul,part_inv w hx,map_one]

lemma D_pow (n : ℕ) : D (t ^ n) = n * t ^ n := by
  induction n with
  | zero =>
    have h := (differential w hp).coeff 1
    rw [map_one] at h
    rw [pow_zero,h,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,(differential w hp).mul,(differential w hp).parameter,ih,Nat.cast_succ]
    ring

lemma integral_raw (x : R) : D (r x) = r x * raw w hp x.val := by
  by_cases hx : x.val = 0
  · rw [show x = 0 from Subtype.ext hx,map_zero,zero_mul]
    simpa only [map_zero] using (differential w hp).coeff 0
  let n := (ord w x.val).toNat
  have hn : (n : B) = ord w x.val := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (nonneg w x)]
  have he : r x = t^n * r (u x) := by rw [← map_pow,← map_mul,integral_part]
  rw [he,(differential w hp).mul,D_pow,raw,hn]
  have hu := red_unit w hx
  calc
    _ = (ord w x.val : B) * t^n * r (u x) +
        t^n * D (r (u x)) * (r (u x) * r (u x.val⁻¹)) := by rw [hu,mul_one]
    _ = _ := by ring

lemma raw_symbol : Symbol w r (raw w hp) where
  zero := by rw [raw,ord_zero,Int.cast_zero,inv_zero,part_zero,map_zero,mul_zero,add_zero]
  mul := by
    intro x y hx hy
    rw [raw,raw,raw,ord_mul _ hx hy,Int.cast_add,part_mul w hx hy,mul_inv,
      part_mul w (inv_ne_zero hx) (inv_ne_zero hy),map_mul,map_mul,(differential w hp).mul]
    calc
      _ = ord w x + D (r (u x)) * r (u x⁻¹) * (r (u y) * r (u y⁻¹)) +
          (ord w y + D (r (u y)) * r (u y⁻¹) * (r (u x) * r (u x⁻¹))) := by ring
      _ = _ := by rw [red_unit w hx,red_unit w hy,mul_one,mul_one]
  add x y := by
    change r (x+y) * raw w hp (x+y : R).val = _
    rw [← integral_raw,← integral_raw,← integral_raw,map_add,(differential w hp).add]

end TameSymbol

section Normalize
local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

local notation "π" => parameter w
local notation "t" => r π

local notation "u" => part w

variable {C : Type} [CommRing C]

variable (hp : w.e < w.resPrime.val)
local notation "d" => raw w hp

lemma raw_difference (x : K) : t ∣ d x - (ord w x : B) := by
  rw [raw,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left ((differential w hp).divisible _) _

lemma raw_unit : IsUnit (d p) := by
  have he : IsUnit (w.e : B) := by
    rw [← map_natCast r]
    exact ((unit w (w.e : R)).mpr (show w.abv ((w.e : R).val) = 1 from e_unit w hp)).map r
  have hv := raw_difference w hp p
  rw [ord_prime,Int.cast_natCast] at hv
  obtain ⟨a,ha⟩ := hv
  rw [sub_eq_iff_eq_add'.mp ha]
  exact ((Commute.all _ _).isNilpotent_mul_right (show IsNilpotent t from
    ⟨_,nilpotent w⟩)).isUnit_add_left_of_commute he (Commute.all _ _)

/-- Normalize by dlog p rather than requiring π^e=p. -/
def log (x : K) : B := d x * ↑(raw_unit w hp).unit⁻¹

lemma normalized : log w hp p = 1 := (raw_unit w hp).mul_val_inv

lemma log_symbol : Symbol w r (log w hp) where
  zero := by rw [log,(raw_symbol w hp).zero,zero_mul]
  mul hx hy := by rw [log,log,log,(raw_symbol w hp).mul hx hy,add_mul]
  add x y := by
    simp only [log,← mul_assoc,(raw_symbol w hp).add,add_mul]

lemma log_difference (x : K) : t ∣ w.e * log w hp x - (ord w x : B) := by
  have h := raw_difference w hp p
  rw [ord_prime,Int.cast_natCast] at h
  have h' := dvd_sub (raw_difference w hp x) (dvd_mul_of_dvd_left h (log w hp x))
  have he : d p * log w hp x = d x := by
    rw [log,mul_left_comm,IsUnit.mul_val_inv,mul_one]
  rwa [sub_mul,he,sub_sub_sub_cancel_left] at h'

lemma integral_log (x : R) : r x * log w hp x.val =
    (differential w hp).D (r x) * ↑(raw_unit w hp).unit⁻¹ := by
  rw [log,← mul_assoc,integral_raw]

/-- A representative, used only in congruences. -/
def lift (x : K) : R :=
  if h : w.e < p then ((show Function.Surjective r from
    Ideal.Quotient.mk_surjective) (log w h x)).choose else 0

def value (x : K) := (lift w x).val

include hp in
lemma reduce_lift (x : K) : r (lift w x) = log w hp x := by
  rw [lift,dite_eq_left hp]
  exact ((show Function.Surjective r from Ideal.Quotient.mk_surjective) (log w hp x)).choose_spec

lemma integral (x : K) : w.abv (value w x) ≤ 1 := (mem w _).mp (lift w x).property

include hp in
lemma reduction (x : K) : w.abv (w.e * value w x - (ord w x : K)) < 1 := by
  obtain ⟨a,ha⟩ := log_difference w hp x
  obtain ⟨a,rfl⟩ := (show Function.Surjective r from Ideal.Quotient.mk_surjective) a
  rw [← reduce_lift w hp,← map_natCast r,← map_mul,← map_intCast r,← map_sub,← map_mul] at ha
  have h := ((mod_eq _ _ _).mp ha).trans_lt w.abv_resPrime_lt_one
  have ht : w.abv ((π*a : R).val) < 1 :=
    (small w _).mp ((parameter_dvd w _).mp (dvd_mul_right _ _))
  have he := (w.isNonarchimedean _ _).trans_lt (max_lt h ht)
  rw [sub_add_cancel] at he
  exact he

end Normalize

section SymbolRules
local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

local notation "π" => parameter w
local notation "t" => r π

local notation "u" => part w

variable {C : Type} [CommRing C]

namespace Symbol
variable {w} {f : integers w →+* C} {l : K → C} (h : Symbol w f l)
include h

lemma one : l 1 = 0 := by
  have e := h.mul one_ne_zero one_ne_zero
  rw [one_mul] at e
  exact (add_left_cancel (a := l 1) ((add_zero _).trans e)).symm

lemma pow (x : K) (n : ℕ) : l (x ^ n) = n * l x := by
  by_cases hx : x = 0
  · cases n with
    | zero => rw [pow_zero,h.one,Nat.cast_zero,zero_mul]
    | succ n => rw [hx,zero_pow (by omega),h.zero,mul_zero]
  induction n with
  | zero => rw [pow_zero,h.one,Nat.cast_zero,zero_mul]
  | succ n ih => rw [pow_succ,h.mul (pow_ne_zero _ hx) hx,ih,Nat.cast_add_one,add_mul,one_mul]

lemma inv {x : K} (hx : x ≠ 0) : l (x⁻¹) = -l x := by
  have e := h.mul (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx,h.one] at e
  exact eq_neg_of_add_eq_zero_left e.symm

lemma zpow {x : K} (hx : x ≠ 0) (n : ℤ) : l (x ^ n) = n * l x := by
  rcases n with n|n
  · rw [Int.ofNat_eq_natCast,zpow_natCast,h.pow,Int.cast_natCast]
  · rw [Int.negSucc_eq,zpow_neg,h.inv (zpow_ne_zero _ hx),← Nat.cast_add_one,zpow_natCast,h.pow,Int.cast_neg,
      Int.cast_natCast,neg_mul]

lemma leibniz (x y : integers w) :
    f (x*y) * l (x*y : integers w).val =
      f x * l x.val * f y + f x * (f y * l y.val) := by
  rw [map_mul,MulMemClass.coe_mul]
  by_cases hx : x.val = 0
  · simp [show x = 0 from Subtype.ext hx]
  by_cases hy : y.val = 0
  · simp [show y = 0 from Subtype.ext hy]
  rw [h.mul hx hy]
  ring

omit h in
lemma map {L : Type} [CommRing L] (φ : C →+* L) (h : Symbol w f l) :
    Symbol w (φ.comp f) (φ ∘ l) where
  zero := by rw [Function.comp_apply,h.zero,map_zero]
  mul hx hy := by simp only [Function.comp_apply,h.mul hx hy,map_add]
  add x y := by
    simpa only [RingHom.comp_apply,Function.comp_apply,map_add,map_mul] using congrArg φ (h.add x y)

end Symbol

end SymbolRules

section UniqueLog
local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

local notation "π" => parameter w
local notation "t" => r π

local notation "u" => part w

variable {C : Type} [CommRing C]

variable (hp : w.e < w.resPrime.val)
local notation "d" => raw w hp

variable (β : ModP w →+* C) {l : K → C} (h : Symbol w (β.comp (reduce w)) l)

local notation "f" => β.comp (reduce w)
local notation "D" => EulerDerivation.D (differential w hp)

include h

/-- The coefficient ring is killed by every symbol. Induct on the
remaining nilpotence exponent of the multiplier z. -/
lemma force (x : R) : (f) x * l x.val = β (D (r x)) * l π := by
  have h0 : (p : C) = 0 := by rw [← map_natCast β,mod_p,map_zero]
  have he (n : ℕ) (z : C) (hz : z * (β t)^n = 0) (a : R) :
      z * ((f) a * l a.val) = z * (β (D (r a)) * l π) := by
    induction n generalizing z a with
    | zero =>
      rw [pow_zero,mul_one] at hz
      rw [hz,zero_mul,zero_mul]
    | succ n ih =>
      obtain ⟨b,y,rfl⟩ := digit w a
      rw [pow_succ',← mul_assoc] at hz
      have ht := ih (z * β t) hz y
      rw [AddMemClass.coe_add,h.add,SubmonoidClass.coe_pow,h.pow,h0,zero_mul,mul_zero,
        zero_add,h.leibniz,map_add,(differential w hp).add,map_pow,← coeff_apply,
        (differential w hp).coeff,zero_add,map_mul,(differential w hp).mul,
        (differential w hp).parameter,map_add,map_mul,map_mul]
      simp only [RingHom.comp_apply] at ht ⊢
      calc
        _ = z * (β t * l π * β (r y)) + z * β t * (β (r y) * l y.val) := by ring
        _ = _ := by rw [ht]; ring
  simpa only [one_mul] using he w.e 1 (by rw [one_mul,← map_pow,nilpotent,map_zero]) x

lemma force_log (x : K) : l x = β (d x) * l π := by
  by_cases hx : x = 0
  · rw [hx,h.zero,(raw_symbol w hp).zero,map_zero,zero_mul]
  have he := force w hp β h (u x)
  rw [RingHom.comp_apply] at he
  have hu := red_unit w hx
  have hv : (u x).val ≠ 0 := by
    intro hz
    have e := parameter_part w x
    rw [hz,mul_zero] at e
    exact hx e.symm
  calc
    _ = l ((π : K) ^ ord w x * (u x : K)) := congrArg l (parameter_part w x).symm
    _ = (ord w x : C) * l π + β (r (u x⁻¹)) * (β (r (u x)) * l (u x).val) := by
      rw [h.mul (zpow_ne_zero _ (parameter_ne _)) hv,h.zpow (parameter_ne w),
        ← mul_assoc,mul_comm (β _),← map_mul,hu,map_one,one_mul]
    _ = _ := by rw [he,raw,map_add,map_intCast,map_mul]; ring

/-- In particular, normalized logarithmic differentiation commutes
with any enlargement of the target through R/p. -/
theorem unique (hn : l p = 1) (x : K) : l x = β (log w hp x) := by
  have he := force_log w hp β h p
  rw [hn] at he
  have e : l π = β (↑(raw_unit w hp).unit⁻¹) := by
    apply ((raw_unit w hp).map β).mul_left_cancel
    rw [← he,← map_mul,IsUnit.mul_val_inv,map_one]
  rw [force_log w hp β h x,e,log,map_mul]

end UniqueLog

section TameChange
local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

local notation "π" => parameter w
local notation "t" => r π

local notation "u" => part w

variable {L : Type} [Field L] [NumberField L] (i : L →+* K)

local notation "v" => w.comap i

def integralMap : integers (v) →+* R :=
  (i.comp (integers (v)).subtype).codRestrict R (fun x => (mem w _).mpr
    (by rw [RingHom.comp_apply,← FinPlace.abv_comap]; exact (mem _ _).mp x.property))

def modMap : ModP (v) →+* B :=
  Ideal.Quotient.lift _ ((r).comp (integralMap w i)) (fun a ha => by
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨b,rfl⟩ := ha
    rw [map_mul,map_natCast,FinPlace.resPrime_comap,mod_p,zero_mul])

lemma commutes (a : integers (v)) : modMap w i (reduce (v) a) = r (integralMap w i a) :=
  rfl

variable (hp : w.e < w.resPrime.val)

lemma restrict : Symbol (v) ((modMap w i).comp (reduce (v))) (log w hp ∘ i) where
  zero := by rw [Function.comp_apply,map_zero,(log_symbol w hp).zero]
  mul hx hy := by
    simp only [Function.comp_apply,map_mul,(log_symbol w hp).mul
      ((map_ne_zero i).mpr hx) ((map_ne_zero i).mpr hy)]
  add x y := by
    simp only [RingHom.comp_apply,commutes,Function.comp_apply]
    rw [map_add (integralMap w i),map_add i]
    exact (log_symbol w hp).add (integralMap w i x) (integralMap w i y)

/-- Independence of the output in a tower of number fields, including
the full nilpotent structure of the quotients modulo p. -/
theorem extension (hq : (w.comap i).e < (w.comap i).resPrime.val) (x : L) :
    log w hp (i x) = modMap w i (log (v) hq x) :=
  unique _ hq _ (restrict w i hp) (by
    rw [Function.comp_apply,map_natCast,FinPlace.resPrime_comap,normalized]) x

include hp in
theorem compatible {w₀ : FinPlace L} (h : w.comap i = w₀)
    (hq : w₀.e < w₀.resPrime.val) (x : L) :
    w.abv (value w (i x) - i (value w₀ x)) ≤ w.abv (p : K) := by
  subst w₀
  apply (mod_eq w (lift w _) (integralMap w i (lift (v) x))).mp
  rw [reduce_lift w hp,← commutes,reduce_lift _ hq,extension w i hp hq]

end TameChange

section TameRational
local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

local notation "π" => parameter w
local notation "t" => r π

local notation "u" => part w

lemma unramified (hp : w.e < p) (he : w.e = 1) (x : K) : log w hp x = ord w x := by
  have h := log_difference w hp x
  have h₀ := nilpotent w
  rw [he,pow_one] at h₀
  rwa [h₀,zero_dvd_iff,he,Nat.cast_one,one_mul,sub_eq_zero] at h

lemma rational_index (v : FinPlace ℚ) : v.e = 1 :=
  le_antisymm (by simpa using e_le_degree v) v.e_pos

lemma rational (hp : w.e < p) (x : ℚ) :
    log w hp (algebraMap ℚ K x) = (MovingLine.order (prime w).place x : B) := by
  have h : (prime w).e < (prime w).resPrime.val :=
    (rational_index _).trans_lt (prime w).resPrime.property.one_lt
  rw [extension w _ hp h]
  change modMap w _ (log (prime w) h x) = _
  rw [unramified _ h (rational_index _)]
  erw [map_intCast]
  rw [MovingLine.order,dite_eq_left (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_fin_pos _)]
  rfl

lemma rat_value (hp : w.e < p) (x : ℚ) :
    w.abv (value w (algebraMap ℚ K x) - MovingLine.order (prime w).place x) ≤ w.abv (p : K) := by
  apply (mod_eq w (lift w _) ((MovingLine.order (prime w).place x : ℤ) : R)).mp
  rw [reduce_lift w hp,map_intCast,rational]

end TameRational

section EulerFormula
local notation "R" => integers w
local notation "p" => w.resPrime.val
local notation "B" => ModP w
local notation "r" => reduce w

local notation "π" => parameter w
local notation "t" => r π

local notation "u" => part w

open Polynomial

variable (hp : w.e < w.resPrime.val)
local notation "D" => EulerDerivation.D (differential w hp)

/-- The additive derivative on the quotient ring R/p. -/
def ordinary (z : B) := D z * ↑(raw_unit w hp).unit⁻¹

local notation "δ" => ordinary w hp

lemma ordinary_apply (x : R) : δ (r x) = r x * log w hp x.val :=
  (integral_log w hp x).symm

lemma ordinary_add (x y : B) : δ (x+y) = δ x + δ y := by
  rw [ordinary,(differential w hp).add,add_mul]; rfl

lemma ordinary_mul (x y : B) : δ (x*y) = δ x * y + x * δ y := by
  unfold ordinary
  rw [(differential w hp).mul]
  ring

lemma at_root {s : R} (hs : s.val ^ w.e = p) : (w.e : B) * log w hp s.val = 1 := by
  rw [← (log_symbol w hp).pow,hs,normalized]

/-- For any uniformizer s with s^e = p, the derivative is exactly
(s/e) d/ds in the coefficient-ring presentation, as in §7. -/
theorem local_formula {s : R} (hs : s.val ^ w.e = p) (P : R[X]) :
    let e := eval₂RingHom (coefficient w) (r s)
    (w.e : B) * δ (e P) = r s * e (derivative P) := by
  let e := eval₂RingHom (coefficient w) (r s)
  have hx : e X = r s := eval₂_X ..
  have he : (w.e : B) * δ (e X) = r s := by
    rw [hx,ordinary_apply,mul_left_comm,at_root w hp hs,mul_one]
  change (w.e : B) * δ (e P) = r s * e (derivative P)
  induction P using Polynomial.induction_on with
  | C a =>
    rw [show e (C a) = coefficient w a from eval₂_C ..,ordinary,
      (differential w hp).coeff,derivative_C,map_zero,zero_mul,mul_zero,mul_zero]
  | add f g hf hg =>
    rw [map_add,ordinary_add,mul_add,hf,hg,map_add,map_add,mul_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,ordinary_mul,derivative_mul,derivative_X,mul_one,
      map_add,map_mul e (derivative _) X]
    rw [mul_add,← mul_assoc,ih,mul_left_comm (w.e : B),he]
    ring

lemma power_unit {s : R} (hs : s.val ^ w.e = p) (n : ℤ) {a : R} (ha : IsUnit a) :
    (w.e : B) * r a * log w hp (s.val ^ n * a.val) =
      (n : B) * r a + w.e * δ (r a) := by
  have h₁ : s.val ≠ 0 := by
    intro he
    rw [he,zero_pow w.e_pos.ne'] at hs
    exact (Nat.cast_ne_zero.mpr w.resPrime.property.ne_zero) hs.symm
  have h₂ : a.val ≠ 0 := (ha.map (R).subtype).ne_zero
  rw [(log_symbol w hp).mul (zpow_ne_zero _ h₁) h₂,(log_symbol w hp).zpow h₁,ordinary_apply]
  calc
    _ = n * r a * (w.e * log w hp s.val) + w.e * (r a * log w hp a.val) := by ring
    _ = _ := by rw [at_root w hp hs,mul_one]

end EulerFormula

end VojtaGVF.Tame
