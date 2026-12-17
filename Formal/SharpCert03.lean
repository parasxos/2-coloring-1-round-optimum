module

public import SharpCoverage

@[expose] public section


/-! Part 4 of 14 of the real contact cover.
The kernel checks every one of these 580 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part075 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part076 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y
            (.z (.leaf 0 0 0) (.leaf 0 0 0))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
      (.z
        (.x
          (.leaf 0 0 0)
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x
          (.y
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
          (.y
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part077 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part078 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part079 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part080 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part081 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y
            (.z (.leaf 0 0 0) (.leaf 0 0 0))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
      (.z
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.leaf 0 0 0) (.leaf 0 0 0))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part082 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part083 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part084 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part085 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.z
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
        (.x
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part086 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
      (.z
        (.leaf 0 0 0)
        (.x
          (.leaf 0 0 0)
          (.y
            (.z
              (.x (.leaf 0 0 0) (.leaf 0 0 0))
              (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
            (.z
              (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
              (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))))), ?_⟩
  decide +kernel

theorem part087 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))))
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
          (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part088 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part089 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part090 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.leaf 0 0 0))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part091 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part092 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.leaf 0 0 0)
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part093 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part094 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part095 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part096 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part097 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part098 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part099 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 40 4 1))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 3 1)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 60 4 1))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 3 1))))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
