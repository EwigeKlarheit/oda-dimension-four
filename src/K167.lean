import K166

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ i j g h k 1 0 1)
include T
theorem expanded (F:S.Final i j) :
    ∃l:I,(∀r,S.brim k g r → r=i ∨ r=j ∨ r=h ∨ r=l) ∧
      ∀ (x:L4), 0≤S.sl i x → 0≤S.sl j x → 0≤S.sl g x → 0≤S.sl k x →
        1+S.sl k x ≤ S.sl h x+S.sl l x := by
  classical
  let U : Finset I := {i,j,g}
  have M := T.base;have N := T.north;have E := T.east
  have L:S.Collar k U := by
    constructor
    · simp [U,M.ik.symm,M.jk.symm,N.jk.symm]
    intro x
    simp [U,M.ij,N.ij,E.ij.symm,T.plane];ring
  have card : U.card=3 := by simp [U,M.ij,N.ij,E.ij.symm]
  obtain ⟨u,B,l,hB,Q,_,hl,hs,_⟩ := M.rotate.swap.next_j
  have hlg : l≠g := by
    rintro rfl
    have hh:=T.plane u.val
    rw [show S.sl l u.val=0 from Q.j0,show S.sl i u.val=0 from Q.i0,
      show S.sl j u.val=0 from Q.h0,show S.sl k u.val=0 from Q.k0,zero_mul] at hh;omega
  have Z:Ends S k U v u h l :=
    ⟨M.k0,Q.k0,extra_iff.mpr ⟨M.h0,M.hk,by simp [U,M.ih.symm,M.jh.symm,N.jh.symm]⟩,
      extra_iff.mpr ⟨Q.j0,Q.jk,by simp [U,Q.ij.symm,Q.jh,hlg]⟩,by rintro rfl;have:=M.h0;omega⟩
  let a:=S.speed v (S.row l) i
  let b:=S.speed v (S.row l) j
  let e:=S.speed v (S.row l) k
  have he (y:L4) : S.sl h y+S.sl l y=B+a*S.sl i y+b*S.sl j y+e*S.sl k y := by
    rw [M.row_sl l,hl,hs];unfold a b e;ring
  have hv : B≤e := by
    by_contra! hn
    apply F.no_three M.jk L (by simp [U]) card Z
    intro y hy
    have hi:=hy i (by simp [U]);have hj:=hy j (by simp [U]);have hg:=hy g (by simp [U])
    rw [T.plane,hi,hj,zero_mul] at hg
    rw [he,hi,hj,mul_zero,mul_zero,show S.sl k y= -1 by omega,mul_neg_one];omega
  have hi := L.no_ties card Z y₁ E.k0
  have hj := L.no_ties card Z y₂ N.k0
  change 1≤S.sl h y₁.val+S.sl l y₁.val at hi
  change 1≤S.sl h y₂.val+S.sl l y₂.val at hj
  rw [he,show S.sl i y₁.val=1 from T.on_i,show S.sl j y₁.val=0 from E.j0,
    show S.sl k y₁.val=0 from E.k0,mul_one,mul_zero,mul_zero] at hi
  rw [he,show S.sl i y₂.val=0 from N.i0,show S.sl j y₂.val=1 from T.on_j,
    show S.sl k y₂.val=0 from N.k0,mul_zero,mul_one,mul_zero] at hj
  refine ⟨l,?_,?_⟩
  · rintro r ⟨hr,hg,w,hw,_,he⟩
    by_cases hu:r∈U
    · simp only [U,Finset.mem_insert,Finset.mem_singleton] at hu;tauto
    have := L.cover_ends card Z hw (extra_iff.mpr ⟨he,hr,hu⟩)
    tauto
  intro x hx hy hg h₃
  rw [he]
  have ht:=T.plane x
  rw [zero_mul,one_mul] at ht
  have h₁ : 0≤B+a-1 := by omega
  have h₂ : 0≤B+b-1 := by omega
  have h₄ : S.sl i x+S.sl j x+S.sl g x=1+S.sl k x := by omega
  have h₅ := congrArg (fun t:ℤ=>(B-1)*t) h₄
  dsimp at h₅
  linarith only [mul_nonneg h₁ hx,mul_nonneg h₂ hy,mul_nonneg (show 0≤B-1 by omega) hg,
    mul_nonneg (show 0≤e-B by omega) h₃,h₅]
end Triangle

end Oda.Concrete.Smooth

