import Mathlib

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

-- il existe un élément primitif α d'ordre q - 1
theorem proposition17 :
    ∃ α : Fˣ, orderOf α = Fintype.card F - 1 ∧
      ∀ x : Fˣ, ∃ k < Fintype.card F - 1, α ^ k = x := by
  -- α a pour ordre l'exposant m le PPCM des ordres
  obtain ⟨α, hα⟩ :=
    Monoid.exists_orderOf_eq_exponent (G := Fˣ) Monoid.ExponentExists.of_finite
  have hm_pos : 0 < Monoid.exponent Fˣ :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  -- Lagrange : m divise q - 1
  have h_le : Monoid.exponent Fˣ ≤ Fintype.card F - 1 := by
    rw [← Fintype.card_units]
    exact Nat.le_of_dvd Fintype.card_pos Group.exponent_dvd_card
  -- Les q - 1 éléments non nuls sont racines de X^m - 1
  have h_ge : Fintype.card F - 1 ≤ Monoid.exponent Fˣ := by
    have hsub : Finset.univ.image (Units.val : Fˣ → F) ⊆
        (nthRoots (Monoid.exponent Fˣ) (1 : F)).toFinset := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_nthRoots hm_pos,
        ← Units.val_pow_eq_pow_val, Monoid.pow_exponent_eq_one, Units.val_one]
    calc Fintype.card F - 1
        = (Finset.univ.image (Units.val : Fˣ → F)).card := by
          rw [Finset.card_image_of_injective _ Units.val_injective,
            Finset.card_univ, Fintype.card_units]
      _ ≤ (nthRoots (Monoid.exponent Fˣ) (1 : F)).toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ Multiset.card (nthRoots (Monoid.exponent Fˣ) (1 : F)) :=
          Multiset.toFinset_card_le _
      _ ≤ Monoid.exponent Fˣ := card_nthRoots _ _
  have hord : orderOf α = Fintype.card F - 1 := by
    rw [hα]
    exact le_antisymm h_le h_ge
  -- Les puissances α^0, ..., α^(q-2) sont distinctes, donc on obtient tout Fˣ
  have himg : (Finset.range (Fintype.card F - 1)).image (fun k => α ^ k)
      = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn, Finset.card_range, Fintype.card_units]
    rw [Finset.coe_range, ← hord]
    exact pow_injOn_Iio_orderOf
  refine ⟨α, hord, fun x => ?_⟩
  have hx : x ∈ (Finset.range (Fintype.card F - 1)).image (fun k => α ^ k) := by
    rw [himg]
    exact Finset.mem_univ x
  simpa using hx

-- du coup le groupe multiplicatif est cyclique
theorem unites_cycliques : IsCyclic Fˣ := by
  obtain ⟨α, -, hgen⟩ := proposition17 (F := F)
  refine ⟨α, fun x => ?_⟩
  obtain ⟨k, -, hk⟩ := hgen x
  exact ⟨(k : ℤ), by simp [hk]⟩
