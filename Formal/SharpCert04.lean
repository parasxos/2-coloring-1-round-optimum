module

public import SharpCoverage

@[expose] public section


/-! Part 5 of 14 of the real contact cover.
The kernel checks every one of these 589 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part100 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 40 4 1)))
      (.z
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y (.leaf 60 3 1) (.leaf 60 3 1)))))
    (.y
      (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 60 3 2))
      (.z (.x (.leaf 60 3 1) (.leaf 60 3 1)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part101 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.x (.leaf 60 4 1) (.leaf 60 3 1)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.x (.leaf 60 4 1) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part102 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 60 4 1) (.leaf 60 4 1)))
        (.x (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)) (.leaf 60 4 1)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 60 4 1) (.leaf 0 0 0)))
        (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))))
    (.y
      (.z (.leaf 60 4 2) (.leaf 60 4 1))
      (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part103 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part104 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.leaf 40 4 1) (.z (.leaf 40 4 1) (.leaf 40 4 1)))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.x
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 3 1)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part105 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part106 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part107 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.leaf 40 4 1) (.leaf 40 4 1))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1)))
        (.leaf 40 4 1))
      (.x (.leaf 40 4 2) (.leaf 40 4 1)))
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.y (.leaf 60 3 1) (.leaf 60 3 1)))
      (.x (.y (.leaf 60 3 1) (.leaf 60 3 1)) (.leaf 60 3 1)))), ?_⟩
  decide +kernel

theorem part108 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part109 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 60 4 1)) (.z (.leaf 0 0 0) (.leaf 60 4 1))))
      (.x
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.y (.leaf 60 4 1) (.leaf 60 4 1))))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 60 4 1)) (.z (.leaf 0 0 0) (.leaf 60 4 1)))
        (.y (.leaf 60 4 1) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part110 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part111 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 60 4 1) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part112 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))
      (.x (.leaf 60 4 1) (.leaf 60 3 1)))
    (.z
      (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))
      (.x (.leaf 60 4 1) (.leaf 60 3 2)))), ?_⟩
  decide +kernel

theorem part113 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z
            (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 60 3 1))
            (.x (.leaf 40 4 1) (.leaf 60 3 1)))
          (.z
            (.x (.y (.leaf 60 3 1) (.leaf 60 4 1)) (.leaf 60 3 1))
            (.x (.leaf 60 3 1) (.leaf 60 3 1))))
        (.y (.leaf 60 3 1) (.leaf 60 3 2)))
      (.x (.y (.z (.leaf 40 4 2) (.leaf 60 3 1)) (.leaf 60 4 1)) (.leaf 60 3 1)))
    (.z
      (.x
        (.y
          (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 2))
          (.z (.x (.leaf 60 4 1) (.leaf 60 4 1)) (.x (.leaf 60 4 1) (.leaf 60 3 1))))
        (.y (.leaf 60 4 1) (.leaf 60 4 1)))
      (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part114 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part115 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part116 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part117 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part118 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part119 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.leaf 60 4 1)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))
    (.y
      (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1))
      (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part120 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part121 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part122 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part123 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.leaf 60 4 1) (.leaf 60 4 1))))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.leaf 60 4 1) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part124 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 60 4 1) (.z (.leaf 60 4 1) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part125 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 60 4 1) (.leaf 60 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 80 4 1))))), ?_⟩
  decide +kernel

theorem part126 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))
      (.x (.leaf 60 4 1) (.leaf 60 4 1)))
    (.z
      (.x (.y (.leaf 60 4 1) (.z (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 60 4 1))
      (.x (.leaf 60 4 1) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
