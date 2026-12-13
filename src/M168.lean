import M167

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {F G W H:Tone}

theorem Stack.no_scale [Fintype α] (L:Stack B P Q false) (A:S.Team z i B N T X)
    (R:S.Outside z i) (hp:S.Spear z i false X P.a p) (hq:S.Spear z i true X Q.a q)
    (ind:p P.e*q P.f≠p P.f*q P.e)
    {d f:ℤ}(hd:0<d)(hf:0<f)
    (he₁:d*p P.e+f*q P.e≤0)(he₂:d*p P.f+f*q P.f≤0)
    (hg₁:d*p Q.e+f*q Q.e≤0)(hg₂:d*p Q.f+f*q Q.f≤0):False:=by
  obtain ⟨F,h,K,M,a,b,l,ha,hb,ef⟩:=L.turn A R hp hq ind
  let g:L4→+ℤ:=d • p+f • q
  let j:=g (X P.a)-g (X Q.a)
  let G:=g+j • n
  have eg(x):G x=d*p x+f*q x+j*n x:=by
    dsimp only [G,g,AddMonoidHom.add_apply,AddMonoidHom.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_id]
  refine L.no_combination A R K M h hp hq ha hb (Int.cast_pos.mpr hd)
    (Int.cast_pos.mpr hf) ef (G:=asTone G) (j:=(j:ℝ)) ?_ ⟨?_,?_⟩ ⟨?_,?_⟩ ?_
  · intro x;rw[asTone_at,eg];push_cast;rfl
  · rw[asTone_at,eg,show n P.e=0 by rw [Pane.e,map_sub,P.block.two,P.block.one,sub_self],
      mul_zero,add_zero];exact_mod_cast he₁
  · rw[asTone_at,eg,show n P.f=0 by rw [Pane.f,map_sub,P.block.three,P.block.one,sub_self],
      mul_zero,add_zero];exact_mod_cast he₂
  · rw[asTone_at,eg,L.horiz.1,mul_zero,add_zero];exact_mod_cast hg₁
  · rw[asTone_at,eg,L.horiz.2,mul_zero,add_zero];exact_mod_cast hg₂
  rw[asTone_at,asTone_at,Int.cast_inj]
  dsimp only [G,j,AddMonoidHom.add_apply,AddMonoidHom.smul_apply]
  rw[P.block.one,L.height,zsmul_eq_mul,zsmul_eq_mul];push_cast;ring

end Oda.Concrete.Smooth

