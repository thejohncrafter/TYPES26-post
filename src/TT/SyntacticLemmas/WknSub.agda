module TT.SyntacticLemmas.WknSub where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.SyntacticLemmas.GenericLemma

private
  data Data : (Γ : Ctx) → Set where
    mk : {Γ : Ctx} (T : Typ Γ) (u : Trm Γ) → Data Γ

  info : GenericLemmaInfo Data
  info .lhs (mk T u) = wkn T ⨟ sub u ⨟ end
  info .rhs (mk T u) = end

  info .case-Γ-𝟙 Γ (mk T u) =
    refl
  info .case-z-𝟙 Γ A (mk T u) =
    refl
  info .case-s-𝟙 Γ A (mk T u) v =
    refl
  info .case-s-te
               Γ (mk T u) Δ A v te
               hrec-Δ hrec-A hrec-v =
    ≅-ops-var⊎trm hrec-Δ hrec-v (≅-ops-wkn hrec-Δ hrec-A)
    
  module Lemmas = MkGenericLemmas Data info

wkn-sub-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ Δ
wkn-sub-ctx Δ T u te = Lemmas.generic-lemma-ctx (mk T u) Δ te

wkn-sub-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ _⊎_.inj₁ {_} {_} {Var Δ} {Trm Δ} v
wkn-sub-var v T u te = Lemmas.generic-lemma-var (mk T u) v te

wkn-sub-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ A
wkn-sub-typ A T u te = Lemmas.generic-lemma-typ (mk T u) A te

wkn-sub-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → t [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ t
wkn-sub-trm t T u te = Lemmas.generic-lemma-trm (mk T u) t te

wkn-sub-var⊎trm
  : {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
  → {Γ : Ctx} (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope Γ Δ)
  → x [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
  ≅ x
wkn-sub-var⊎trm x T u te = Lemmas.generic-lemma-var⊎trm (mk T u) x te
