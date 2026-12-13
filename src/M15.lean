import M14

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

omit [Fintype I] in
theorem Team.clean (A:S.Team z i B N T X) (a:α) :
    S.Legal z i (B a) (N a) (N a (X a)):=by rw [(A.hit a).eq];exact A.valid _

omit [Fintype I] in
theorem Team.distinct (A:S.Team z i B N T X) : Function.Injective X:=by
  intro a b e
  by_contra hn
  have h:=(A.hit b).fit.2 a hn
  rw [←e,(A.hit a).eq] at h;exact h.false

omit [Fintype I] in
theorem Team.below (A:S.Team z i B N T X) (hb:b≠a):
    N a (X b)<N a (X a):=by rw [(A.hit a).eq];exact (A.hit b).fit.2 a hb.symm

omit [Fintype I] in
theorem Seal.replace [DecidableEq α] (A:S.Seal z i B N T)
    (H:S.Legal z i (B a) n t) (hx:∀x,S.Fit i N T a x→ t≤n x):
    S.Seal z i B (Function.update N a n) (Function.update T a t):=by
  constructor
  · intro b
    by_cases h:b=a
    · subst b;simpa using H
    simpa [h] using A.valid b
  intro x h
  by_contra! h'
  have hf:S.Fit i N T a x:=⟨h,fun b hb=>by simpa [hb] using h' b⟩
  exact (hx x hf).not_gt (by simpa using h' a)

omit [Fintype I] in
theorem Fit.replace [DecidableEq α] (H:S.Fit i N T a x) (n:L4→+ℤ):
    S.Contact i (Function.update N a n) (Function.update T a (n x)) a x:=by
  exact ⟨⟨H.1,fun b hb=>by simpa [hb] using H.2 b hb⟩,by simp⟩

end Oda.Concrete.Smooth

