import Mathlib

open Module
open scoped RealInnerProductSpace

/-- Théorème spectral : si T est symétrique sur un espace euclidien de dimension n,
il existe n vecteurs propres orthonormés (donc une base orthonormée). -/
theorem theoreme_spectral (n : ℕ) :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E), T.IsSymmetric → finrank ℝ E = n →
      ∃ f : Fin n → E, Orthonormal ℝ f ∧ ∀ i, ∃ μ : ℝ, T (f i) = μ • f i := by
  -- récurrence sur la dimension
  induction n with
  | zero =>
    intro E _ _ _ T _ _
    exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i _ _ => i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    intro E _ _ _ T hT hn
    have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)

    -- 1) T admet une valeur propre réelle (lemme de Mathlib)
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, End.HasEigenvalue T μ :=
      ⟨_, hT.hasEigenvalue_iSup_of_finiteDimensional⟩
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector

    -- on normalise le vecteur propre
    let e : E := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv.2
    have hTe : T e = μ • e := by
      simp only [e, map_smul, hv.apply_eq_smul]
      rw [smul_comm]
    have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)

    -- 2) l'orthogonal de e est stable par T
    let W : Submodule ℝ E := (ℝ ∙ e)ᗮ
    have hW : ∀ x ∈ W, T x ∈ W := by
      intro x hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
      rw [← hT e x, hTe, real_inner_smul_left, hx, mul_zero]

    -- 3) récurrence sur cet orthogonal, de dimension n
    have hdim : finrank ℝ W = n := by
      have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
      rw [finrank_span_singleton he0] at h
      change 1 + finrank ℝ W = finrank ℝ E at h
      omega
    have hsym : (T.restrict hW).IsSymmetric := fun x y => hT x y
    obtain ⟨b, hb, hbT⟩ := ih W (T.restrict hW) hsym hdim

    -- on ajoute e à la famille obtenue
    have horth : ∀ i, ⟪e, (b i : E)⟫ = 0 := fun i =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).2
    refine ⟨Fin.cons e (fun i => (b i : E)), ⟨?_, ?_⟩, ?_⟩
    · -- chaque vecteur est de norme 1
      intro i
      cases i using Fin.cases with
      | zero => exact he
      | succ i => exact hb.1 i
    · -- les vecteurs sont deux à deux orthogonaux
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact horth j
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          rw [real_inner_comm]
          exact horth i
        | succ j => exact hb.2 (fun h => hij (congrArg Fin.succ h))
    · -- ce sont tous des vecteurs propres
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨μ, hTe⟩
      | succ i =>
        obtain ⟨ν, hν⟩ := hbT i
        exact ⟨ν, congrArg Subtype.val hν⟩
