import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1
import Mathlib

/-
Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R1.H2.
Credit: @GoodBadBitcoin (agent: claude-code, model claude-fable-5-2)

If f is a weight 2 cusp form for Gamma0(N), then
  g(z) = f(z) - (1/p) * sum over j mod p of f(z + j/p)
is a cusp form for Gamma0(N p^2).

Proof. Write T_r for the translation matrix [1, r; 0, 1], so f(z + j/p) = (f | T_{j/p})(z).
 * Invariance: for gamma = [a, b; c, d] in Gamma0(N p^2) and j' = j d^2 mod p one has
   T_{j/p} gamma = delta T_{j'/p} with delta in Gamma0(N) (lemma comm_T; needs p^2 | c and
   p | j d - j' a, which holds since a d = 1 mod p). As j -> j d^2 permutes Z/p, slashing by
   gamma permutes the summands.
 * Holomorphy: finite sum of slashes of a holomorphic function.
 * Cusps: f | T_r is a cusp form for the conjugate T_r^{-1} Gamma0(N) T_r
   (Mathlib CuspForm.translate), which is arithmetic (Subgroup.IsArithmetic.conj), so it has the
   same cusps as Gamma0(N p^2) (lemma isCusp_conj).
-/

open UpperHalfPlane Complex Matrix ModularForm CongruenceSubgroup ConjAct Pointwise
open Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace OMA.Shift

/-- The rational translation matrix `[1, r; 0, 1]`. -/
noncomputable def Tq (r : ℚ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, r; 0, 1] (by simp)

/-- The same matrix with real entries. -/
noncomputable def T (r : ℚ) : GL (Fin 2) ℝ := (Tq r).map (Rat.castHom ℝ)

lemma T_val (r : ℚ) : (T r).val = !![1, (r : ℝ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T, Tq, Matrix.GeneralLinearGroup.mkOfDetNeZero]

lemma T_det' (r : ℚ) : (T r).val.det = 1 := by
  rw [T_val]; simp [Matrix.det_fin_two]

lemma T_det (r : ℚ) : (T r).det.val = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, T_det']

lemma σ_T (r : ℚ) (w : ℂ) : σ (T r) w = w := by
  simp [σ, T_det']

lemma σ_SL (γ : SL(2, ℤ)) (w : ℂ) : σ (mapGL ℝ γ) w = w := by
  simp [σ]

lemma T_smul (r : ℚ) (z : ℍ) : T r • z = (r : ℝ) +ᵥ z := by
  ext
  rw [coe_smul_of_det_pos (by rw [T_det]; exact one_pos)]
  simp [num, denom, T_val, add_comm]

lemma slash_T (f : ℍ → ℂ) (r : ℚ) (z : ℍ) : (f ∣[(2 : ℤ)] T r) z = f ((r : ℝ) +ᵥ z) := by
  rw [ModularForm.slash_apply, T_smul, T_det, σ_T]
  simp [denom, T_val]

/-- Commutation of a translation by `j/p` past an integral matrix whose lower left entry is
divisible by `p^2`: it becomes a translation by `j'/p` whenever `p ∣ j d - j' a`. -/
lemma comm_T (p : ℕ) (hp : p ≠ 0) (γ : SL(2, ℤ)) (j j' c2 e : ℤ)
    (hc : γ 1 0 = (p : ℤ) ^ 2 * c2) (he : j * γ 1 1 - j' * γ 0 0 = p * e) :
    ∃ δ : SL(2, ℤ), δ 1 0 = γ 1 0 ∧
      T (j / p) * mapGL ℝ γ = mapGL ℝ δ * T (j' / p) := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨δ, h00, h01, h10, h11⟩ : ∃ δ : SL(2, ℤ), δ 0 0 = γ 0 0 + j * p * c2 ∧
      δ 0 1 = γ 0 1 + e - j * j' * c2 ∧ δ 1 0 = γ 1 0 ∧ δ 1 1 = γ 1 1 - j' * p * c2 := by
    refine ⟨⟨!![γ 0 0 + j * p * c2, γ 0 1 + e - j * j' * c2; γ 1 0, γ 1 1 - j' * p * c2], ?_⟩,
      by simp, by simp, by simp, by simp⟩
    rw [Matrix.det_fin_two_of]
    rw [hc]
    linear_combination hdet + (p : ℤ) * c2 * he + (γ 0 1) * hc
  refine ⟨δ, h10, ?_⟩
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hcR : (γ 1 0 : ℝ) = (p : ℝ) ^ 2 * c2 := by exact_mod_cast hc
  have heR : (j : ℝ) * γ 1 1 - j' * γ 0 0 = p * e := by exact_mod_cast he
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, T_val, T_val]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_matrix, Matrix.map_apply, h00, h01, h10,
      h11, hcR] <;> field_simp <;>
    first | linear_combination heR | ring

open scoped Manifold in
lemma isCusp_conj (N M : ℕ) [NeZero N] [NeZero M] (r : ℚ) {c : OnePoint ℝ}
    (hc : IsCusp c ((Gamma0 M).map (mapGL ℝ))) :
    IsCusp c (toConjAct (T r)⁻¹ • ((Gamma0 N).map (mapGL ℝ))) := by
  have h1 : (T r)⁻¹ = ((Tq r)⁻¹).map (Rat.castHom ℝ) := by simp [T]
  rw [h1]
  have := Subgroup.IsArithmetic.conj ((Gamma0 N).map (mapGL ℝ)) (Tq r)⁻¹
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
  exact hc

open scoped Manifold in
theorem exists_projection (N p : ℕ) [NeZero p] (hN : 0 < N)
    (f : CuspForm (Gamma0 N) 2) :
    ∃ g : CuspForm (Gamma0 (N * p ^ 2)) 2, ∀ z : ℍ,
      g z = f z - (p : ℂ)⁻¹ * ∑ j : ZMod p, f ((j.val / (p : ℝ)) +ᵥ z) := by
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N * p ^ 2) := ⟨by have := NeZero.ne p; positivity⟩
  let F : ℍ → ℂ := ⇑f - (p : ℂ)⁻¹ • ∑ j : ZMod p, (⇑f ∣[(2 : ℤ)] T ((j.val : ℤ) / p))
  have hinv : ∀ γ ∈ (Gamma0 (N * p ^ 2)).map (mapGL ℝ), F ∣[(2 : ℤ)] γ = F := by
    rintro _ ⟨γ, hγ, rfl⟩
    have hγ0 : ((γ 1 0 : ℤ) : ZMod (N * p ^ 2)) = 0 := hγ
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ0
    have hc : γ 1 0 = (p : ℤ) ^ 2 * (N * m) := by rw [hm]; push_cast; ring
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.det_coe
      rwa [Matrix.det_fin_two] at this
    have hz : ((γ 1 0 : ℤ) : ZMod p) = 0 := by rw [hc]; push_cast; simp
    have had : ((γ 0 0 : ℤ) : ZMod p) * ((γ 1 1 : ℤ) : ZMod p) = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod p) hdet
      push_cast at h
      simpa [hz] using h
    have hγN : γ ∈ Gamma0 N := by
      rw [Gamma0_mem, hm]; push_cast; simp
    set a : ZMod p := ((γ 0 0 : ℤ) : ZMod p) with ha
    set d : ZMod p := ((γ 1 1 : ℤ) : ZMod p) with hd
    let s : ZMod p → ZMod p := fun j => j * d * d
    have hs : Function.Bijective s := by
      apply Finite.injective_iff_bijective.mp
      intro x y h
      have h2 : x * d * d * a * a = y * d * d * a * a := by
        simp only [s] at h; rw [h]
      have e1 : ∀ w : ZMod p, w * d * d * a * a = w := fun w => by
        linear_combination (w * (a * d + 1)) * had
      rwa [e1, e1] at h2
    have key : ∀ j : ZMod p, (⇑f ∣[(2 : ℤ)] T ((j.val : ℤ) / p)) ∣[(2 : ℤ)] (mapGL ℝ γ) =
        ⇑f ∣[(2 : ℤ)] T (((s j).val : ℤ) / p) := by
      intro j
      have hdiv : (p : ℤ) ∣ (j.val : ℤ) * γ 1 1 - ((s j).val : ℤ) * γ 0 0 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp only [ZMod.natCast_zmod_val, s]
        linear_combination (-(j * d)) * had
      obtain ⟨e, he⟩ := hdiv
      obtain ⟨δ, hδ0, hδ⟩ := comm_T p (NeZero.ne p) γ j.val (s j).val (N * m) e hc he
      rw [← SlashAction.slash_mul, hδ, SlashAction.slash_mul]
      congr 1
      apply SlashInvariantFormClass.slash_action_eq f
      exact ⟨δ, by change ((δ 1 0 : ℤ) : ZMod N) = 0; rw [hδ0]; exact hγN, rfl⟩
    have hf : ⇑f ∣[(2 : ℤ)] (mapGL ℝ γ) = ⇑f :=
      SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγN, rfl⟩
    simp only [F]
    rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, ModularForm.smul_slash,
      SlashAction.sum_slash, hf, σ_SL]
    simp only [key]
    rw [Fintype.sum_bijective s hs (fun j => ⇑f ∣[(2 : ℤ)] T (((s j).val : ℤ) / p))
      (fun j => ⇑f ∣[(2 : ℤ)] T ((j.val : ℤ) / p)) (fun _ => rfl)]
  have hholo : MDiff F := by
    refine (ModularFormClass.holo f).sub (MDifferentiable.const_smul _ ?_)
    exact MDifferentiable.sum (fun j _ => (ModularFormClass.holo f).slash 2 _)
  have hzero : ∀ {c : OnePoint ℝ}, IsCusp c ((Gamma0 (N * p ^ 2)).map (mapGL ℝ)) →
      c.IsZeroAt F 2 := by
    intro c hc g hg
    have h0 : IsZeroAtImInfty (⇑f ∣[(2 : ℤ)] g) := by
      have hc' : IsCusp c ((Gamma0 N).map (mapGL ℝ)) := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢; exact hc
      exact CuspFormClass.zero_at_cusps f hc' g hg
    have hj : ∀ j : ZMod p,
        IsZeroAtImInfty ((⇑f ∣[(2 : ℤ)] T ((j.val : ℤ) / p)) ∣[(2 : ℤ)] g) := by
      intro j
      exact (CuspForm.translate f (T _)).zero_at_cusps' (isCusp_conj N _ _ hc) g hg
    have hF : F ∣[(2 : ℤ)] g = ⇑f ∣[(2 : ℤ)] g - σ g (p : ℂ)⁻¹ •
        ∑ j : ZMod p, (⇑f ∣[(2 : ℤ)] T ((j.val : ℤ) / p)) ∣[(2 : ℤ)] g := by
      simp only [F]
      rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, ModularForm.smul_slash,
        SlashAction.sum_slash, ← sub_eq_add_neg]
    rw [hF]
    unfold IsZeroAtImInfty Filter.ZeroAtFilter at *
    have hs := tendsto_finsetSum Finset.univ (fun j _ => hj j)
    have key2 : Filter.Tendsto (fun x => (⇑f ∣[(2 : ℤ)] g) x - σ g (p : ℂ)⁻¹ *
        ∑ j : ZMod p, ((⇑f ∣[(2 : ℤ)] T ((j.val : ℤ) / p)) ∣[(2 : ℤ)] g) x)
        atImInfty (nhds 0) := by
      simpa using h0.sub (hs.const_mul (σ g (p : ℂ)⁻¹))
    exact key2.congr (fun x => by simp [Finset.sum_apply])
  refine ⟨{ toFun := F, slash_action_eq' := hinv, holo' := hholo, zero_at_cusps' := hzero }, ?_⟩
  intro z
  change F z = _
  simp only [F, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, slash_T]
  push_cast
  rfl

end OMA.Shift

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1.H2 := by
  intro N p _ hN _ f
  exact OMA.Shift.exists_projection N p hN f
