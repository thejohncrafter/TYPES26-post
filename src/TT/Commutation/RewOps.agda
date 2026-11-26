module TT.Commutation.RewOps where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.Commutation.GenericLemma
open import TT.Commutation.RewWkn
open import TT.Commutation.RewSub
open import TT.Commutation.RewRew

rew-ops-ctx
  : {knd : OpKnd}
  → (Δ : Ctx)
  → {Γ : Ctx} (σ : Ops knd Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → Δ [ rew T₁ T₂ ⧺ te ] [ (σ , T₂) ⧺ (te [ rew T₁ T₂ ]) ]
  ≅ Δ [ (σ , T₁)  ⧺ te ] [ rew (T₁ [ σ ]) (T₂ [ σ ]) ⧺ (te [ σ , T₁ ]) ]
rew-ops-ctx {Wkn} = rew-wkn-ctx
rew-ops-ctx {Sub} = rew-sub-ctx
rew-ops-ctx {Rew} = rew-rew-ctx

rew-ops-typ
  : {knd : OpKnd}
  → {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → A [ rew T₁ T₂ ⧺ te ] [ (σ , T₂) ⧺ (te [ rew T₁ T₂ ]) ]
  ≅ A [ (σ , T₁)  ⧺ te ] [ rew (T₁ [ σ ]) (T₂ [ σ ]) ⧺ (te [ σ , T₁ ]) ]
rew-ops-typ {Wkn} = rew-wkn-typ
rew-ops-typ {Sub} = rew-sub-typ
rew-ops-typ {Rew} = rew-rew-typ

rew-ops-trm
  : {knd : OpKnd}
  → {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → t [ rew T₁ T₂ ⧺ te ] [ (σ , T₂) ⧺ (te [ rew T₁ T₂ ]) ]
  ≅ t [ (σ , T₁)  ⧺ te ] [ rew (T₁ [ σ ]) (T₂ [ σ ]) ⧺ (te [ σ , T₁ ]) ]
rew-ops-trm {Wkn} = rew-wkn-trm
rew-ops-trm {Sub} = rew-sub-trm
rew-ops-trm {Rew} = rew-rew-trm
