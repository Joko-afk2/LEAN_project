import Mathlib

--approfondir sur Curry–Howard

--eval calcule une expression en gros
#eval 1 + 1

#eval (12 + 8) * 3
--donnent 2 et 60 du coup

--check regarde le type d'une experssion
#check 1 --entier
#check Nat --type



--prop = type des propositons mathémtiques

#check True -- donne prop
#check 3 = 3+1 --donne prop aussi

#check Real.pi
#check Real.sqrt 2

--==================

theorem reflexivity (n : Nat) :
n =n := by rfl
#check @reflexivity

--=====

theorem implication (P : Prop) : P → P := by
  intro h
  exact h
