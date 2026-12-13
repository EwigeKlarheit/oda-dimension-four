import P78

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal

section
variable {F : Diagonal S i B X β o e r s H P Q a b c d}

def Rows.swap (T : F.Rows z) : F.exchange.Rows z :=
  ⟨T.B₀,T.A,T.D,T.C,T.u,T.v,T.loY,T.loX,T.hiY,T.hiX,T.rise,
    by linarith only [T.fall],fun x h=>by
      change 0<T.B₀*F.yi x+T.A*F.xi x+T.u*F.zi x
      rw [add_comm (T.B₀*F.yi x)];exact T.low _ h,fun x h=>by
      change T.D*(F.yi x-1)+T.C*(F.xi x-1)+T.v*F.zi x<0
      rw [add_comm (T.D*(F.yi x-1))];exact T.high _ h⟩

end
variable (F : Diagonal S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem rows : Nonempty (F.Rows z) := by
  have h₁ := F.strict A 0 1 (by decide)
  have h₂ := F.strict A 0 2 (by decide)
  have h₃ := F.strict A 3 2 (by decide)
  have h₄ := F.strict A 3 1 (by decide)
  have h₅ := F.strict A 0 4 (by decide)
  have h₆ := F.strict A 3 7 (by decide)
  simp only [F.p0,F.p1,F.p2,F.p3,F.p4,F.p7,map_add,map_zsmul] at h₁ h₂ h₃ h₄ h₅ h₆
  simp only [zsmul_eq_mul,Int.cast_id] at h₆
  have site (j : Fin 8) (hj : B (F.l j)=β) (x) (hx : S.LowSite z i β x) :
      N (F.l j) o + F.xi x*N (F.l j) e + F.yi x*N (F.l j) r + F.zi x*N (F.l j) s
        < N (F.l j) (X (F.l j)) := by
    have eq := congrArg (N (F.l j)) (F.expand ((Zone.shelf hx).trans (F.origin A).symm))
    simp only [map_add,map_zsmul] at eq
    simp only [zsmul_eq_mul,Int.cast_id] at eq
    rw [←eq];exact (A.clean _).site (hj.symm ▸ hx)
  refine ⟨-N (F.l 0) e,-N (F.l 0) r,N (F.l 3) e,N (F.l 3) r,
    -N (F.l 0) s,N (F.l 3) s,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · linarith only [h₆]
  · intro x hx
    have h := site 0 F.b0 x hx
    rw [F.p0] at h
    linarith only [h]
  intro x hx
  have h := site 3 F.b3 x hx
  rw [F.p3,map_add,map_add] at h
  linarith only [h]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
