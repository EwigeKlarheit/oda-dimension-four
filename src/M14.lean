import M13

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem weight_cross {C:Set α} (hC:C.Finite) (f g:α→ℤ) (hf:∀a∈C,0<f a)
    (hg:∃a∈C,g a≤0):
    ∃ k m:ℤ,0≤k ∧ 0<m ∧ (∀a∈C,0≤k*f a+m*g a) ∧ (∃a∈C,k*f a+m*g a=0):=by
  classical
  obtain ⟨b,hb,h'⟩:=hg
  obtain ⟨a,ha,hm⟩:=Finset.exists_max_image hC.toFinset
    (fun a=>Rat.divInt (-g a) (f a)) ⟨b,hC.mem_toFinset.mpr hb⟩
  have ha':=hC.mem_toFinset.mp ha
  have hx(x)(h:x∈C):0≤(-g a)*f x+f a*g x:=by
    have :=(Rat.divInt_le_divInt (hf x h) (hf a ha')).mp (hm x (hC.mem_toFinset.mpr h))
    linarith only [this]
  refine ⟨-g a,f a,?_,hf _ ha',hx,a,ha',by ring⟩
  apply nonneg_of_mul_nonneg_left _ (hf _ hb)
  linarith only [hx b hb,mul_nonpos_of_nonneg_of_nonpos (hf _ ha').le h']

omit [Fintype I] in
theorem Legal.pivot {m k:ℤ} {r:L4→+ℤ} (H:S.Legal z i c n (n x))
    (G:S.Legal z i c r (r x)) (hk:0≤k) (hm:0<m):
    S.Legal z i c (k • n + m • r) ((k • n + m • r) x):=by
  intro p hp
  rw [map_add,map_zsmul,map_zsmul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      AddMonoidHom.add_apply,AddMonoidHom.smul_apply,AddMonoidHom.smul_apply]
  simp only [zsmul_eq_mul,Int.cast_id,Int.cast_add,Int.cast_mul]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (H p hp).le (show (0:ℝ)≤k by exact_mod_cast hk))
    (mul_lt_mul_of_pos_left (G p hp) (show (0:ℝ)<m by exact_mod_cast hm))

end Oda.Concrete.Smooth

