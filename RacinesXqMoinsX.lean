import Mathlib

open Polynomial
-- le groupe commutatif ( F_q est un corps fini de q =2^d éléments)
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

--  en gros, F est l'ensemble des racines de Xq - X et on a que q = |F|
theorem proposition16 :
    {x : F | (X ^ Fintype.card F - X : F[X]).IsRoot x} = Set.univ := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, IsRoot.def,
    eval_sub, eval_pow, eval_X, sub_eq_zero]
  by_cases hx : x = 0
  · -- dans le cas où 0 est racine
    subst hx
    rw [zero_pow Fintype.card_ne_zero]
  · -- Lagrange qui est dans le groupe multiplicatif
    have h : (Units.mk0 x hx) ^ Fintype.card Fˣ = 1 := pow_card_eq_one
    have h' : x ^ (Fintype.card F - 1) = 1 := by
      simpa [Fintype.card_units] using congrArg Units.val h
    calc x ^ Fintype.card F
        = x ^ (Fintype.card F - 1 + 1) := by
          rw [Nat.sub_add_cancel Fintype.card_pos]
      _ = x := by rw [pow_succ, h', one_mul]
