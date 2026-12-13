import M19

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem Legal.room (R:S.Outside z i) (H:S.Legal z i c n t) {p:R4}
    (hp:S.Zone z i c p):extend n p+1≤t:=by
  obtain ⟨y,hy,he⟩:=R.crown hp n
  exact (add_le_add_left he _).trans (show (n y:ℝ)+1≤t by
    exact_mod_cast (show n y+1≤t by have :=H.site hy;omega))

theorem Legal.bend (R:S.Outside z i) (H:S.Legal z i c n (n x))
    {r:L4→+ℤ} (G:S.Legal z i c r t):
    ∃m:ℤ,S.Legal z i c (m • n+r) ((m • n+r) x) :=by
  let m:=max 0 (t-r x)
  refine ⟨m,?_⟩
  intro p hp
  have hm:(t:ℝ)-r x≤m:=by exact_mod_cast (show t-r x≤m from le_max_right _ _)
  have ha:=mul_le_mul_of_nonneg_left (H.room R hp) (show (0:ℝ)≤m by
    exact_mod_cast (show 0≤m from le_max_left _ _))
  simp only [map_add,map_zsmul,LinearMap.add_apply,LinearMap.smul_apply,AddMonoidHom.add_apply,
    AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,Int.cast_add,Int.cast_mul]
  linarith only [ha,hm,G p hp]

end Oda.Concrete.Smooth

