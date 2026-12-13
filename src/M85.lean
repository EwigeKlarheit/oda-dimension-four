import M84

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

structure Roof (S:Smooth V I) (v:V) (i j h k:I) (Q:Tone) : Prop extends S.Board v i j h k where
  down : Q (S.step v j)<0
  flat : Q (S.step v h)≤0
  last : Q (S.step v k)≤0

theorem loud_roof (HQ:S.Loud i Q): ∃v:V,∃j h k,S.Roof v i j h k Q:=by
  classical
  let W:=Finset.univ.filter (fun v:V=>S.level i v=0)
  obtain ⟨u,hu⟩:=S.touches i
  obtain ⟨v,hv,ht⟩:=W.exists_max_image (fun w=>Q w) ⟨u,by simp[W,S.level_zero,hu]⟩
  have h₁:=(Finset.mem_filter.mp hv).2
  have hn:∀j,S.level j v=0→i≠j→Q (S.step v j)≤0:=by
    intro j hj hi
    obtain ⟨w,k,hk,hw⟩:=S.edge_exists v j ((S.level_zero _ _).mp hj)
    have ha:=S.base_edge h₁ ((S.level_zero _ _).mp hj) hi.symm hw
    have hp:Q w≤Q v:=ht w (by simp [W,ha])
    rw[hw,map_add,map_zsmul,zsmul_eq_mul] at hp
    exact le_of_not_gt fun hh=> by linarith only [hp,mul_pos (show (0:ℝ)<k from Int.cast_pos.mpr (by omega)) hh]
  obtain ⟨j,h,k,M⟩:=single_board h₁
  have hj:=hn j M.j0 M.ij
  have hh:=hn h M.h0 M.ih
  have hk:=hn k M.k0 M.ik
  rcases hj.lt_or_eq with h'|h'
  · exact ⟨_,_,_,_,M,h',hh,hk⟩
  rcases hh.lt_or_eq with h''|h''
  · exact ⟨_,_,_,_,M.rotate,h'',hk,hj⟩
  rcases hk.lt_or_eq with h'''|h'''
  · exact ⟨_,_,_,_,M.rotate.rotate,h''',hj,hh⟩
  obtain ⟨d,hd,he⟩:=HQ
  have hq:=M.pitch Q (v.val+d)
  rw[map_add,S.sl_add,hd,show S.sl i v=0 from h₁,h',h'',h'''] at hq
  exact (he (by push_cast at hq;linarith only [hq])).elim

end Oda.Concrete.Smooth

