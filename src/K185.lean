import K184

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Bend
variable (B:S.Bend v w i j h k g l r 1 0 c (-1))
include B
omit [Fintype I] in
theorem trident {u:V} (hu:S.level h u=0) (hl:S.level l u=0) :
    S.level j u+S.level k u+S.level g u=1 := by
  have he:=B.fromTop u.val
  rw [show S.sl h u.val=0 from hu,show S.sl l u.val=0 from hl,mul_zero,mul_zero,sub_zero] at he
  change S.sl j u.val+S.sl k u.val+S.sl g u.val=1;omega

theorem trident_rows {e:I} (hw:S.brim l h e) : e=j ∨ e=k ∨ e=g := by
  obtain ⟨he,he',u,hl,hh,hf⟩:=hw
  have hg:=B.trident hh hl
  have := S.level_nonneg j u
  have := S.level_nonneg k u
  have := S.level_nonneg g u
  obtain ⟨y,N,_⟩:=B.bottom
  have hgj:g≠j := by
    rintro rfl;have := B.second;have := B.top.j0;omega
  have H:=B.top
  by_cases hj:S.level j u=0
  · by_cases hk:S.level k u=0
    · have Q:S.Board u l j h k:=⟨hl,hj,hh,hk,N.ij,N.ih,N.ik,N.jh,N.jk,N.hk⟩
      have := Q.all_rows hf;tauto
    have Q:S.Board u l j h g:=⟨hl,hj,hh,by omega,N.ij,N.ih,H.ij,N.jh,hgj.symm,H.jh.symm⟩
    have := Q.all_rows hf;tauto
  have Q:S.Board u l g h k := ⟨hl,by omega,hh,by omega,H.ij,H.ih,H.ik,H.jh,H.jk,H.hk⟩
  have := Q.all_rows hf;tauto

theorem paired_triangle (F:S.Final i j) (hc:c≤r) : False := by
  apply B.paired_end F
  intro u hh hl e he hne
  have ed:=B.trident hh hl
  have hj:=S.level_nonneg j u
  have hk:=S.level_nonneg k u
  have hg:=S.level_nonneg g u
  have ht:=B.fromTop (S.warp h u)
  rw [warp_zero hh,warp_hold hl B.top.ih,mul_zero,mul_one,sub_zero,mul_neg_one] at ht
  rcases B.trident_rows he with rfl|rfl|rfl
  · rw [warp_hold (show S.level k u=0 by omega) B.base.hk.symm,
      warp_hold (show S.level g u=0 by omega) B.top.jh] at ht;omega
  · rw [warp_hold (show S.level j u=0 by omega) B.base.jh,
      warp_hold (show S.level g u=0 by omega) B.top.jh] at ht;omega
  rw [warp_hold (show S.level j u=0 by omega) B.base.jh,
      warp_hold (show S.level k u=0 by omega) B.base.hk.symm] at ht;omega
end Bend

end Oda.Concrete.Smooth

