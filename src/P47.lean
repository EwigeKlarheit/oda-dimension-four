import P46

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty.Grid
open Oda.Exterior.CaseII
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}
variable {F : Grid S i B X β o e r s H P Q 1 0 m 1}
variable {a b u v w l p q : ℝ}
variable (M : F.Slopes z a b u v w l p q)
include M

omit [Fintype I] in
theorem Slopes.band (e : ¬ F.Xten z) : F.Band z := by
  intro x hx hz
  rcases le_or_gt (F.yi x) 0 with hy|hy
  · exact .inr ⟨hz,M.sw hx hz hy,by simpa using hy⟩
  have h : 1≤F.yi x := by omega
  have he := le_antisymm hz (le_of_not_gt (fun lt=>e ⟨_,hx,lt,h⟩))
  have hg := M.se hx hz h
  rw [he,mul_zero] at hg
  exact .inl ⟨he,hg,h⟩

variable (A : S.Team z i B N T X) [Fintype α] (R : S.Outside z i)
include A R

theorem Slopes.far (e : ¬ F.Xten z) : FarSite m a b w l := by
  obtain ⟨x,hx,hz,hu⟩ := (F.necessary A R (M.band e)).1
  have hux : 1 < F.xi x-m*F.yi x := by simpa only [ji,ui,one_mul,sub_self,zero_mul,add_zero] using hu
  have hy : 1≤F.yi x := by
    by_contra! h
    have hq : F.xi x≤m*F.yi x := M.symm.se hx (by change F.yi x≤0;omega) hz
    omega
  have hz' : (((F.zi x-1).toNat:ℕ):ℝ)=(F.zi x:ℝ)-1 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0≤F.zi x-1 by omega)
  have hy' : (((F.yi x-1).toNat:ℕ):ℝ)=(F.yi x:ℝ)-1 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0≤F.yi x-1 by omega)
  have h' : (1:ℝ)<F.xi x-m*(F.yi x:ℝ) := by exact_mod_cast hux
  refine ⟨(F.zi x-1).toNat,(F.yi x-1).toNat,F.xi x + (m:ℝ)*(1-F.yi x-F.zi x),?_,?_,?_⟩
  · rw [hz'];linarith only [h']
  · rw [hz',hy'];linarith only [M.hi x hx]
  rw [hz',hy'];linarith only [M.one x hx]

end LastForty.Grid

end Oda.Concrete.Smooth
