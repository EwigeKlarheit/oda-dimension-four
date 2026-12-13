import P48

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
theorem Slopes.pair_eq (h : x∈F.north z) :
    ((F.pair x).1:ℝ)= -(F.yi x:ℝ) ∧ ((F.pair x).2:ℝ)=(F.xi x:ℝ)-1 := by
  have hs := M.sw h.1 h.2.1.le h.2.2
  unfold pair
  constructor
  · exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr h.2.2)
  exact_mod_cast Int.toNat_of_nonneg (show 0≤F.xi x-1 by omega)

variable (A : S.Team z i B N T X) [Fintype α] (R : S.Outside z i)
include A R

theorem Slopes.obs (hy : ¬ F.Xboth z) (hc : ¬F.corner z) :
    Obstruction v q (F.exchange.Xboth z) := by
  classical
  have fin : (F.north z).Finite := (zoneSites_finite R.one β).subset (fun _ h=>h.1)
  let T' := fin.toFinset.image F.pair
  have ne : T'.Nonempty := (fin.toFinset_nonempty.mpr (F.north_site A R hy)).image _
  refine ⟨T',ne,?_,?_⟩
  · rintro ⟨u,hu,hmax⟩
    obtain ⟨y,h₁,rfl⟩ := Finset.mem_image.mp hu
    have hy' := fin.mem_toFinset.mp h₁
    apply hc
    refine ⟨y,hy',fun w hw=>?_⟩
    obtain ⟨hj,hk⟩ := hmax _ (Finset.mem_image_of_mem F.pair (fin.mem_toFinset.mpr hw))
    change (-F.yi w).toNat ≤ (-F.yi y).toNat at hj
    change (F.xi w-1).toNat ≤ (F.xi y-1).toNat at hk
    have := M.sw hy'.1 hy'.2.1.le hy'.2.2
    have := hy'.2.2
    omega
  intro u hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  have hx' := fin.mem_toFinset.mp hx
  obtain ⟨hj,hk⟩ := M.pair_eq hx'
  have h₀ := M.lo _ hx'.1
  have h₁ := M.ten _ hx'.1
  rw [hx'.2.1,Int.cast_zero] at h₀ h₁
  refine ⟨?_,?_,fun h=>⟨x,hx'.1,?_,hx'.2.1.le⟩⟩
  · rw [hj,hk];linarith only [h₀]
  · rw [hj,hk];linarith only [h₁]
  change F.yi x<0
  change 0<(-F.yi x).toNat at h
  omega

end LastForty.Grid

end Oda.Concrete.Smooth
