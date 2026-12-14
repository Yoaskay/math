module

public import VojtaGVF.RelativeDifferent
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
固定数体 M を添加するときの一様性。整な原始元の多項式の微分を使い、
任意の K 上で同じ正整数を相対 different に入れる。
-/

@[expose] public section
noncomputable section
open NumberField Module Polynomial
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
namespace VojtaGVF.Tower
open Different

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M]

/-- 固定数体の整な原始元。 -/
private lemma generator (M : Type) [Field M] [NumberField M] :
    ∃ x : 𝓞 M, Algebra.adjoin ℚ {(x : M)} = ⊤ := by
  obtain ⟨α,hα⟩ := Field.exists_primitive_element ℚ M
  have ht : Algebra.adjoin ℚ {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), hα]
    rfl
  obtain ⟨d,hd,-,hx⟩ := Place.exists_denominator (fun _ : Unit => α) (Set.finite_range _)
  refine ⟨⟨_,hx ()⟩, top_unique ?_⟩
  rw [← ht]
  apply Algebra.adjoin_le
  refine Set.singleton_subset_iff.mpr ?_
  let S := Algebra.adjoin ℚ {(d : M) * α}
  have h : (d : M) * α ∈ S := Algebra.subset_adjoin (by simp)
  have he : (d : ℚ) • α ∈ S := by simpa [Algebra.smul_def] using h
  have hn : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  change α ∈ S.toSubmodule
  simpa only [inv_smul_smul₀ hn] using S.toSubmodule.smul_mem ((d : ℚ)⁻¹) he

private lemma derivative_ne (x : 𝓞 M) :
    aeval x (derivative (minpoly ℤ x)) ≠ 0 := by
  let y := algebraMap (𝓞 M) M x
  have h := (Algebra.IsSeparable.isSeparable ℚ y).aeval_derivative_ne_zero (minpoly.aeval ℚ y)
  rw [show minpoly ℚ y = _ from minpoly.isIntegrallyClosed_eq_field_fractions ℚ M
      (Algebra.IsIntegral.isIntegral (R := ℤ) x), derivative_map, aeval_map_algebraMap] at h
  intro he
  exact h (by
    change aeval ((IsScalarTower.toAlgHom ℤ (𝓞 M) M) x) _ = 0
    rw [aeval_algHom_apply, he, map_zero])

variable [Algebra K L] [Algebra M L]

private lemma generates (x : 𝓞 M) (hx : Algebra.adjoin ℚ {(x : M)} = ⊤)
    (h : Algebra.adjoin K (Set.range (algebraMap M L)) = ⊤) :
    Algebra.adjoin K {algebraMap (𝓞 L) L (algebraMap (𝓞 M) (𝓞 L) x)} = ⊤ := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 M) M L]
  let S := Algebra.adjoin K {algebraMap M L (x : M)}
  refine top_unique ?_
  rw [← h]
  apply Algebra.adjoin_le
  rintro _ ⟨y,rfl⟩
  have hy : y ∈ Algebra.adjoin ℚ {(x : M)} := hx.symm ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact Algebra.subset_adjoin (Set.mem_singleton _)
  | algebraMap r =>
    rw [← IsScalarTower.algebraMap_apply ℚ M L, IsScalarTower.algebraMap_apply ℚ K L]
    exact S.algebraMap_mem _
  | add _ _ _ _ hu hv => rw [map_add]; exact S.add_mem hu hv
  | mul _ _ _ _ hu hv => rw [map_mul]; exact S.mul_mem hu hv

private lemma derivative_mem (x : 𝓞 M) (hx : Algebra.adjoin ℚ {(x : M)} = ⊤)
    (h : Algebra.adjoin K (Set.range (algebraMap M L)) = ⊤) :
    algebraMap (𝓞 M) (𝓞 L) (aeval x (derivative (minpoly ℤ x))) ∈
      differentIdeal (𝓞 K) (𝓞 L) := by
  let y := algebraMap (𝓞 M) (𝓞 L) x
  let P := (minpoly ℤ x).map (algebraMap ℤ (𝓞 K))
  have e : aeval y P = 0 := by
    unfold P
    rw [aeval_map_algebraMap]
    change aeval (IsScalarTower.toAlgHom ℤ (𝓞 M) (𝓞 L) x) _ = _
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral y) e
  have hd := aeval_derivative_mem_differentIdeal (𝓞 K) K L y (generates x hx h)
  have hd' : aeval y (derivative P) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    rw [hQ, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ hd
  unfold P at hd'
  rw [derivative_map, aeval_map_algebraMap] at hd'
  change IsScalarTower.toAlgHom ℤ (𝓞 M) (𝓞 L) _ ∈ _
  rw [← aeval_algHom_apply]
  exact hd'

/-- `a` は固定数体だけで決まり、合成体での相対 different に属する。 -/
theorem exists_integer (M : Type) [Field M] [NumberField M] :
    ∃ a : ℕ, 0 < a ∧ ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [Algebra M L], Algebra.adjoin K (Set.range (algebraMap M L)) = ⊤ →
      (a : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  obtain ⟨x,hx⟩ := generator M
  let I := Ideal.span {aeval x (derivative (minpoly ℤ x))}
  have hn : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (derivative_ne x)
  refine ⟨I.absNorm, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn), ?_⟩
  intro K L _ _ _ _ _ _ h
  have hd := (Ideal.span_singleton_le_iff_mem _).mpr <| show
      aeval x (derivative (minpoly ℤ x)) ∈
        Ideal.comap (algebraMap (𝓞 M) (𝓞 L)) (differentIdeal (𝓞 K) (𝓞 L)) from
      derivative_mem x hx h
  have he := Ideal.mem_comap.mp (hd I.absNorm_mem)
  rw [map_natCast] at he
  exact he

attribute [local instance] FractionRing.liftAlgebra

private lemma disc_le {a : ℕ} (ha : 0 < a)
    (hmem : (a : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L)) :
    disc L - disc K ≤ Real.log a := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  have hp : 0 < (finrank ℚ L : ℝ) := by exact_mod_cast finrank_pos (R := ℚ) (M := L)
  rw [relative_disc K L, div_le_iff₀ hp, mul_comm, ← Real.log_pow]
  refine Real.log_le_log ?_ ?_
  · exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp differentIdeal_ne_bot)
  · exact_mod_cast Nat.le_of_dvd (pow_pos ha _) hd

/-- 固定数体 `M` との合成。両体の交わりや線形無関連性には条件がない。
`C` は `K` や接触を測る関数を選ぶ前に決まる。 -/
theorem fixed_compositum (M : Type) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [Algebra M L], Algebra.adjoin K (Set.range (algebraMap M L)) = ⊤ →
      disc L - disc K ≤ C ∧
      ∀ f : Place K → ℝ, Function.HasFiniteSupport f →
        0 ≤ count f - count (f ∘ Place.comap (algebraMap K L)) ∧
          count f - count (f ∘ Place.comap (algebraMap K L)) ≤ C := by
  obtain ⟨a,ha,h⟩ := exists_integer M
  refine ⟨Real.log a, ?_⟩
  intro K L _ _ _ _ _ _ hL
  have hd := disc_le ha (h K L hL)
  refine ⟨hd, fun f hf => ?_⟩
  have hb := relative_bounds (algebraMap K L) hf
  exact ⟨hb.1, hb.2.trans hd⟩

/-- 全ての合成体について一様に、固定整数の素因子以外では相対不分岐。 -/
theorem fixed_unramified (M : Type) [Field M] [NumberField M] :
    ∃ a : ℕ, 0 < a ∧ ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [Algebra M L], Algebra.adjoin K (Set.range (algebraMap M L)) = ⊤ →
      ∀ w : FinPlace L, ¬ w.resPrime.val ∣ a → w.relE (algebraMap K L) = 1 := by
  obtain ⟨a,ha,h⟩ := exists_integer M
  refine ⟨a,ha,?_⟩
  intro K L _ _ _ _ _ _ hL w hw
  have hu : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      hw ((w.natCast_mem a).mp ((Ideal.dvd_iff_le.mp hd) (h K L hL)))
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

end VojtaGVF.Tower
