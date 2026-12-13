import M52

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

def tilt (S:Smooth V I) (j h k:I) : L4→+L4 where
  toFun x:=![0,-S.row j x,-S.row h x,-S.row k x]
  map_zero':=by ext t;fin_cases t <;> simp
  map_add' x y:=by ext t;fin_cases t <;> simp [add_comm]

omit [Fintype I] in
theorem tilt_sub (S:Smooth V I) (j h k:I) (x y:L4):
    S.lift j h k x-S.lift j h k y=S.tilt j h k (x-y):=by
  ext t;fin_cases t <;> simp [lift,tilt,sl]

structure Double (X:α→L4) (n:L4→+ℤ) (t:ℤ) : Prop where
  bound : ∀a,n (X a)=t ∨ n (X a)=t+1
  bottom : ∃a,n (X a)=t
  top : ∃a,n (X a)=t+1

theorem Team.howe [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8) :
    ∃n t,Double X n t:=by
  obtain ⟨v,j,h,k,M⟩:=S.basis_at i
  obtain ⟨l,H⟩:=(A.cloud h₀ M).howe
  obtain ⟨a,ha⟩:=H.bottom
  obtain ⟨b,hb⟩:=H.top
  let n:=l.comp (S.tilt j h k)
  have he(c):n (X c)-n (X a)=l (S.lift j h k (X c)):=by
    rw[←map_sub,AddMonoidHom.comp_apply,←tilt_sub,map_sub,ha,sub_zero]
  refine ⟨n,n (X a),?_,⟨a,rfl⟩,b,?_⟩
  · intro c;have :=he c;have :=H.bound c;omega
  have :=he b;omega

end Oda.Concrete.Smooth

