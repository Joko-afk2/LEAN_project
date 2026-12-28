import Mathlib

theorem congr_iff_meme_reste (n : ℕ) (_hn : 0 < n) (x y : ℤ) :
    (n : ℤ) ∣ (x - y) ↔ x % (n : ℤ) = y % (n : ℤ) := by
  constructor
  --sens direct →
    rintro ⟨k, hk⟩
    have h : x = y + (n : ℤ) * k := by linarith
    rw [h, Int.add_mul_emod_self_left]
  -- (←) Sens indirect
    intro h
    refine ⟨x / (n : ℤ) - y / (n : ℤ), ?_⟩
    have hx := Int.mul_ediv_add_emod x n   -- n * (x / n) + x % n = x
    have hy := Int.mul_ediv_add_emod y n   -- n * (y / n) + y % n = y
    rw [mul_sub]
    linarith
