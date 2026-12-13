import P140

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty
namespace Normalize
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b c d t' : ℤ} {n n' : L4 →+ ℤ}
  {R : Pane X n t} {U : Pane X n' t'}

namespace Base
variable (D : Base R U a b c d)
include D

theorem entries (h : separate R U) : a≠0 ∧ b≠0 ∧ c≠0 ∧ d≠0 := by
  have aux {u v : L4} {k : ℤ} (hu : u=R.e ∨ u=R.f) (hv : v=U.e ∨ v=U.f)
      (hkv : v=k • u) (hk : k=1 ∨ k= -1) : False := by
    obtain ⟨e,f⟩ := h u hu v hv
    rcases hk with rfl|rfl
    · rw [one_smul] at hkv;exact e hkv.symm
    rw [neg_smul,one_smul] at hkv
    exact f (by rw [hkv,neg_neg])
  have t := D.det
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    rw [e,zero_mul] at t
    exact aux (k:=b) (.inr rfl) (.inl rfl)
      (by rw [D.left,e,zero_smul,zero_add]) (unit (v:=c) (by omega))
  · intro e
    rw [e,zero_mul] at t
    exact aux (k:=a) (.inl rfl) (.inl rfl)
      (by rw [D.left,e,zero_smul,add_zero]) (unit (v:=d) (by omega))
  · intro e
    rw [e,mul_zero,mul_comm a] at t
    exact aux (k:=d) (.inr rfl) (.inr rfl)
      (by rw [D.right,e,zero_smul,zero_add]) (unit (v:=a) (by omega))
  intro e
  rw [e,mul_zero,mul_comm b] at t
  exact aux (k:=c) (.inl rfl) (.inr rfl)
    (by rw [D.right,e,zero_smul,add_zero]) (unit (v:=b) (by omega))

theorem first : Base R (turn U) (-a) (-b) c d :=
  ⟨by rw [turn_e,D.left,neg_smul,neg_smul];abel,(turn_f _).trans D.right,by
    rw [neg_mul,neg_mul];have := D.det;omega⟩

theorem second : Base R (across U) a b (-c) (-d) :=
  ⟨(across_e _).trans D.left,by rw [across_f,D.right,neg_smul,neg_smul];abel,
    by rw [mul_neg,mul_neg];have := D.det;omega⟩

theorem reversed : Base (across R) U a (-b) c (-d) :=
  ⟨by rw [across_e,across_f,neg_smul,smul_neg,neg_neg];exact D.left,
    by rw [across_e,across_f,neg_smul,smul_neg,neg_neg];exact D.right,
    by rw [mul_neg,neg_mul];have := D.det;omega⟩

theorem swap : Base R U.swap c d a b :=
  ⟨D.right,D.left,by rw [mul_comm c,mul_comm d];have := D.det;omega⟩

end Base

end Normalize
end LastForty

end Oda.Concrete.Smooth
