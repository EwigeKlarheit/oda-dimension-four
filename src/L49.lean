import L48

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

namespace Triangle
variable (T:S.Triangle v y₁ y₂ h k g i j 1 c d')
include T

theorem ceiling_slide {p:R4} (H:S.OuterRim i j p)
    (bad:¬1+c ≤ S.floors p h+S.floors p k+S.floors p g):
    S.floors p h+S.floors p k+S.floors p g=c:=by
  have he:=T.packed p
  rw [H.sum,H.tight,mul_one,mul_zero,add_zero] at he
  have low: (c:ℝ) - 1 < (S.floors p h:ℝ)+S.floors p k+S.floors p g:=by
    unfold floors
    linarith only [he,Int.lt_floor_add_one (S.pack p h),
      Int.lt_floor_add_one (S.pack p k),Int.lt_floor_add_one (S.pack p g)]
  have low':c-1 < S.floors p h+S.floors p k+S.floors p g:=by exact_mod_cast low
  omega

theorem slide {d:R4} {u:ℝ} (hu:0≤u) (hi:S.normal i d=0) (hj:0<S.normal j d)
    (R:S.Outside z i) (H:S.OuterRim i j (embed z+u • d))
    (bad:¬1+c ≤ S.floors (embed z+u • d) h+S.floors (embed z+u • d) k+S.floors (embed z+u • d) g):
    ∃t:ℝ,0≤t ∧ ∃x∈S.plank i j 1 0,embed z+t • d-embed x∈hull V :=by
  let p:=fun t:ℝ=> embed z+t • d
  let q:=S.floors (p u)
  have hc:q h+q k+q g=c:=T.ceiling_slide H bad
  let f:=fun l t=>S.pack (p t) l-q l
  let F:=fun t=>max (f h t) (max (f k t) (f g t))
  have hn:1≤(d':ℝ):=by exact_mod_cast T.grows_up R
  have sum (t):S.pack (p t) i=1:=by simp [p,pack_shift,pack_int,R.one,hi]
  have eq (t):S.pack (p t) h+S.pack (p t) k+S.pack (p t) g=
      2+(c:ℝ)+d'*S.pack (p t) j:=by rw [T.packed,sum,mul_one]
  have lower : F u≤1:=by
    have hl(l):f l u≤1:=by
      change S.pack (p u) l-(⌊S.pack (p u) l⌋:ℝ)≤1
      linarith only [Int.lt_floor_add_one (S.pack (p u) l)]
    exact max_le (hl _) (max_le (hl _) (hl _))
  have upper:1≤F 0:=by
    have j0:3≤S.pack (p 0) j:=by
      simp only [p,zero_smul,add_zero,pack_int]
      exact_mod_cast (H.side.belt R.one R.nonneg R.miss).2
    have hq:(q h:ℝ)+q k+q g=c:=by exact_mod_cast hc
    by_contra! hm
    simp only [F,max_lt_iff,f] at hm
    have hh:=mul_le_mul_of_nonneg_right hn (show 0≤S.pack (p 0) j by linarith)
    linarith only [hm.1,hm.2.1,hm.2.2,hq,hh,j0,eq 0]
  have cf(l):Continuous (f l):=by
    change Continuous (fun t:ℝ=>S.pack (embed z+t • d) l-q l)
    simp only [pack_shift]
    fun_prop
  have cF:Continuous F:=(cf h).max ((cf k).max (cf g))
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc' hu cF.continuousOn (show (1:ℝ)∈Set.Icc (F u) (F 0) from ⟨lower,upper⟩)
  have ht':0≤S.pack (p t) j:=by
    have h:=H.tight
    unfold p;rw [pack_shift] at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_right ht.2 hj.le]
  obtain ⟨h₁,ha,hb,hg,hs⟩:=three_slide hc hn ht' (eq t) he
  have nn (l) (hl:S.Flank i l) : 0≤(q l:ℝ):=by exact_mod_cast floors_nonneg (H.inside _ hl)
  exact ⟨t,ht.1,T.collect (sum t) ht' h₁ ((nn h T.base.roll.rotate.flank).trans ha)
    ((nn k T.base.roll.rotate.rotate.flank).trans hb) ((nn g T.east.roll.rotate.flank).trans hg) hs⟩

end Triangle

end Oda.Concrete.Smooth

