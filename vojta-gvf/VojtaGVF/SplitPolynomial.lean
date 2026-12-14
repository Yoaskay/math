module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Minpoly.Finite
import all OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
import Mathlib.FieldTheory.Separable

/-!
§4, splitting the marks over a possibly transcendental coefficient
field M. The Belyi construction for rational coefficients combines the
remaining rational marks. Here we keep them, and instead use the
moving-mark bound. Two multiplicity lemmas from that construction
already apply over any algebraically closed field of characteristic zero.
-/

@[expose] public section
noncomputable section
open Polynomial
open OAI.NumberTheory.Vojta.Unbounded

namespace VojtaGVF.Marked

variable {M K : Type} [Field M] [Field K] [Algebra M K]

/-- A polynomial of degree at most d covering the images of the roots.
Use the minimal polynomial in M[X]/(p), as in OAI's Belyi construction. -/
private lemma images (K : Type) [Field K] [Algebra M K] {p : M[X]} (hp : p ≠ 0) (f : M[X]) :
    ∃ q : M[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree ∧
      ∀ x : K, aeval x p = 0 → aeval (aeval x f) q = 0 := by
  let y := AdjoinRoot.mk p f
  have : Module.Finite M (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  refine ⟨minpoly M y, minpoly.ne_zero (IsIntegral.of_finite M y),
    (minpoly.natDegree_le y).trans ?_, fun x hx => ?_⟩
  · rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]
  · let g := AdjoinRoot.liftAlgHom p (Algebra.ofId M K) x hx
    have e : g y = aeval x f := rfl
    rw [← e,aeval_algHom_apply,minpoly.aeval,map_zero]

variable [CharZero M]

/-- Carry all the prescribed finite points and all finite critical
values to M. Infinity is marked separately. No algebraicity of M/ℚ. -/
theorem split_values (K : Type) [Field K] [Algebra M K] (p : M[X]) (hp : p ≠ 0) :
    ∃ (R : M[X]) (S : Finset M), 0 < R.natDegree ∧ S.Nonempty ∧
      ∀ z : K, aeval z p = 0 ∨ aeval z R.derivative = 0 →
        ∃ b ∈ S, aeval z R = algebraMap M K b := by
  classical
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : p.natDegree = 0
    · refine ⟨X,{0}, by simp, Finset.singleton_nonempty _, fun z hz => ?_⟩
      rw [eq_C_of_natDegree_eq_zero hn,aeval_C,map_eq_zero,derivative_X,map_one] at hz
      exact (hp (by rw [eq_C_of_natDegree_eq_zero hn,hz.resolve_right one_ne_zero,map_zero])).elim
    obtain ⟨q,hq,hd,hc⟩ := images K (derivative_ne_zero.mpr hn) p
    obtain ⟨R,S,hr,_,hs⟩ := ih _ (h ▸ hd.trans_lt (natDegree_derivative_lt hn)) q hq rfl
    refine ⟨R.comp p,insert (aeval (0 : M) R) S,?_,Finset.insert_nonempty _ _,fun z hz => ?_⟩
    · rw [natDegree_comp]
      exact Nat.mul_pos hr (Nat.pos_of_ne_zero hn)
    rw [aeval_comp]
    rcases hz with hz|hz
    · exact ⟨_,Finset.mem_insert_self ..,by rw [hz,← aeval_algebraMap_apply K, map_zero]⟩
    rw [derivative_comp,map_mul,aeval_comp,mul_eq_zero] at hz
    obtain ⟨b,hb,he⟩ := hs _ (hz.imp_left (hc z))
    exact ⟨b,Finset.mem_insert_of_mem hb,he⟩

/-- A polynomial cutting out the finite marked fibre. The two
divisibilities record the support. The degree equality is the
Riemann–Hurwitz count, including the mark at infinity. -/
structure SplitFibre (p : M[X]) where
  R : M[X]
  S : Finset M
  E : M[X]
  degree : 0 < R.natDegree
  marks : S.Nonempty
  size : E.natDegree = (S.card - 1) * R.natDegree + 1
  quotient : (∏ b ∈ S, (X - C b)).comp R = R.derivative * E
  covers : ∀ b ∈ S, ∃ m : ℕ, R - C b ∣ E ^ m
  roots : ∀ z : AlgebraicClosure M, aeval z p = 0 → aeval z E = 0

/-- Remain over M, using the multiplicity comparison over its closure. -/
private theorem quotient {P d : M[X]} (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ z : AlgebraicClosure M, aeval z d = 0 → aeval z P = 0) :
    ∃ E : M[X], P = d * E ∧ P ∣ E ^ P.natDegree := by
  let i := algebraMap M (AlgebraicClosure M)
  have hdP : d ∣ P := by
    apply (map_dvd_map' i).mp
    apply Belyi.dvd_of_dvd_derivative (by rwa [natDegree_map])
    · rw [derivative_map]
      exact Polynomial.map_dvd _ hd
    · simpa only [IsRoot,eval_map,i,← aeval_def] using h
  obtain ⟨E,hE⟩ := hdP
  have hP0 := ne_zero_of_natDegree_gt hP
  have hE0 := right_ne_zero_of_mul (hE ▸ hP0)
  refine ⟨E,hE,(map_dvd_map' i).mp ?_⟩
  rw [Polynomial.map_pow,← natDegree_map i]
  apply Belyi.dvd_support_pow (Polynomial.map_ne_zero hP0) (Polynomial.map_ne_zero hE0)
  rw [derivative_map,← Polynomial.map_mul]
  exact Polynomial.map_dvd _ (dvd_trans (dvd_of_eq hE) (mul_dvd_mul_right hd E))

theorem split_fibre (p : M[X]) (hp : p ≠ 0) : Nonempty (SplitFibre p) := by
  classical
  obtain ⟨R,S,hR,hS,h⟩ := split_values (AlgebraicClosure M) p hp
  let Q := ∏ b ∈ S, (X - C b)
  let P := Q.comp R
  have hdeg : P.natDegree = S.card * R.natDegree := by
    rw [show P = Q.comp R from rfl, natDegree_comp]
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun b _ => monic_X_sub_C b)]
    simp
  have hpos : 0 < P.natDegree := hdeg.symm ▸ Nat.mul_pos (Finset.card_pos.mpr hS) hR
  have root (z : AlgebraicClosure M) (hz : aeval z p = 0 ∨ aeval z R.derivative = 0) :
      aeval z P = 0 := by
    obtain ⟨b,hb,he⟩ := h z hz
    unfold P Q
    rw [aeval_comp,map_prod]
    exact Finset.prod_eq_zero hb (by rw [map_sub,aeval_X,aeval_C,he,sub_self])
  have hd : derivative R ∣ derivative P := by rw [derivative_comp]; exact dvd_mul_right ..
  obtain ⟨E,hE,hdiv⟩ := quotient hpos hd (fun z hz => root z (.inr hz))
  refine ⟨⟨R,S,E,hR,hS,?_,hE,?_,?_⟩⟩
  · have hz := mul_ne_zero_iff.mp (hE ▸ ne_zero_of_natDegree_gt hpos)
    rw [hE,natDegree_mul hz.1 hz.2,natDegree_derivative] at hdeg
    have : R.natDegree ≤ S.card * R.natDegree := Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr hS)
    rw [Nat.sub_mul,one_mul]
    omega
  · intro b hb
    refine ⟨_,dvd_trans ?_ hdiv⟩
    obtain ⟨G,hG⟩ : X - C b ∣ Q := Finset.dvd_prod_of_mem (fun r => X - C r) hb
    unfold P
    rw [hG,mul_comp,sub_comp,X_comp,C_comp]
    exact dvd_mul_right ..
  · intro z hz
    have h' := map_dvd (aeval z) hdiv
    rw [root z (.inl hz),map_pow,zero_dvd_iff] at h'
    exact of_not_not fun hn => pow_ne_zero _ hn h'

namespace SplitFibre

variable {p : M[X]} (s : SplitFibre p)

omit [CharZero M] in
lemma E_ne : s.E ≠ 0 := ne_zero_of_natDegree_gt (by rw [s.size]; exact Nat.succ_pos _)

include s in
/-- For every polynomial supported on p, multiplication by the reduced
pullback clears the poles of the logarithmic derivative. -/
lemma clears {g : M[X]} (hg : g ≠ 0) (hd : g ∣ p) :
    g ∣ g.derivative * s.E := by
  let i := algebraMap M (AlgebraicClosure M)
  apply (map_dvd_map' i).mp
  rw [Polynomial.map_mul,← derivative_map]
  apply (isRoot_of_isRoot_iff_dvd_derivative_mul (Polynomial.map_ne_zero hg)).mp
  intro z hz
  have h := map_dvd (aeval z) hd
  have he : aeval z g = 0 := by simpa only [IsRoot,eval_map,i,← aeval_def] using hz
  rw [he,zero_dvd_iff] at h
  simpa only [IsRoot,eval_map,i,← aeval_def] using s.roots z h

/-- This includes the unramified case of marks already over M. -/
lemma divides (hp : Squarefree p) : p ∣ s.E := by
  let i := algebraMap M (AlgebraicClosure M)
  apply hp.isRadical p.natDegree
  apply (map_dvd_map' i).mp
  rw [Polynomial.map_pow,← natDegree_map i]
  apply Belyi.dvd_support_pow (Polynomial.map_ne_zero hp.ne_zero) (Polynomial.map_ne_zero s.E_ne)
  rw [derivative_map,← Polynomial.map_mul]
  exact Polynomial.map_dvd _ (s.clears hp.ne_zero dvd_rfl)

/-- The polynomial multiplying dlog g has degree at most
(#finite marks − 1) deg R after its poles are cleared. -/
theorem numerator {g : M[X]} (hg : g ≠ 0) (hd : g ∣ p) :
    ∃ m : M[X], g.derivative * s.E = g * m ∧
      m.natDegree ≤ (s.S.card - 1) * s.R.natDegree := by
  by_cases h : g.natDegree = 0
  · exact ⟨0,by rw [eq_C_of_natDegree_eq_zero h,derivative_C,zero_mul,mul_zero],
      by rw [natDegree_zero]; exact Nat.zero_le _⟩
  obtain ⟨m,hm⟩ := s.clears hg hd
  have hn : m ≠ 0 := right_ne_zero_of_mul (hm ▸ mul_ne_zero (derivative_ne_zero.mpr h) s.E_ne)
  have e := congrArg natDegree hm
  rw [natDegree_mul (derivative_ne_zero.mpr h) s.E_ne,natDegree_derivative,s.size,
    natDegree_mul hg hn] at e
  exact ⟨m,hm,by omega⟩

/-- The residual factor really is reduced. In the identity
P=R'E the zeros of P are exactly those of E. The derivative of the
split polynomial in R is coprime to E after composition. -/
theorem reduced : Squarefree s.E := by
  classical
  let Q := ∏ b ∈ s.S, (X - C b)
  let P := Q.comp s.R
  have he : P = s.R.derivative * s.E := s.quotient
  have hr : s.R.derivative ≠ 0 := derivative_ne_zero.mpr s.degree.ne'
  have hp : P ≠ 0 := he.trans_ne (mul_ne_zero hr s.E_ne)
  have hsep : IsCoprime Q Q.derivative :=
    (separable_prod_X_sub_C_iff' (f := id) (s := s.S)).mpr fun _ _ _ _ h => h
  have hc : IsCoprime s.E (Q.derivative.comp s.R) :=
    (hsep.map (compRingHom s.R)).of_isCoprime_of_dvd_left
      (show s.E ∣ P by rw [he]; exact dvd_mul_left ..)
  refine IsRadical.squarefree s.E_ne fun n f hf => hc.dvd_of_dvd_mul_left ?_
  rw [← mul_dvd_mul_iff_left hr,← he,← mul_assoc,← derivative_comp]
  let i := algebraMap M (AlgebraicClosure M)
  apply (map_dvd_map' i).mp
  rw [Polynomial.map_mul,← derivative_map]
  apply (isRoot_of_isRoot_iff_dvd_derivative_mul (Polynomial.map_ne_zero hp)).mp
  intro z hz
  have hz' : aeval z P = 0 := by simpa only [IsRoot,eval_map,i,← aeval_def] using hz
  unfold P Q at hz'
  rw [prod_comp,map_prod,Finset.prod_eq_zero_iff] at hz'
  obtain ⟨b,hb,hz'⟩ := hz'
  rw [sub_comp,X_comp,C_comp] at hz'
  obtain ⟨m,hm⟩ := s.covers b hb
  have hpow := map_dvd (aeval z) (hm.trans (pow_dvd_pow_of_dvd hf m))
  rw [hz',zero_dvd_iff,map_pow,map_pow] at hpow
  have h : aeval z f = 0 := of_not_not fun hn => pow_ne_zero m (pow_ne_zero n hn) hpow
  simpa only [IsRoot,eval_map,i,← aeval_def] using h

end SplitFibre
end VojtaGVF.Marked
