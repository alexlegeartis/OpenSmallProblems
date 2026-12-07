import UlamTable

namespace OSP.UlamExact
private def t_e31 : Table := #[7028284352090,
86,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_0 : checkRows (rep 3 ++ branch 3 true) t_e31 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_4 : checkRows (rep 3 ++ branch 3 true) t_e31 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_8 : checkRows (rep 3 ++ branch 3 true) t_e31 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_12 : checkRows (rep 3 ++ branch 3 true) t_e31 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_16 : checkRows (rep 3 ++ branch 3 true) t_e31 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_20 : checkRows (rep 3 ++ branch 3 true) t_e31 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_24 : checkRows (rep 3 ++ branch 3 true) t_e31 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_28 : checkRows (rep 3 ++ branch 3 true) t_e31 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_32 : checkRows (rep 3 ++ branch 3 true) t_e31 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_36 : checkRows (rep 3 ++ branch 3 true) t_e31 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_40 : checkRows (rep 3 ++ branch 3 true) t_e31 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e31_44 : checkRows (rep 3 ++ branch 3 true) t_e31 44 45=true := by decide +kernel
private theorem rows_e31 : checkRows (rep 3 ++ branch 3 true) t_e31 0 ((rep 3 ++ branch 3 true).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e31_0 (join_rows (by decide) (by decide) rows_e31_4 (join_rows (by decide) (by decide) rows_e31_8 (join_rows (by decide) (by decide) rows_e31_12 (join_rows (by decide) (by decide) rows_e31_16 (join_rows (by decide) (by decide) rows_e31_20 (join_rows (by decide) (by decide) rows_e31_24 (join_rows (by decide) (by decide) rows_e31_28 (join_rows (by decide) (by decide) rows_e31_32 (join_rows (by decide) (by decide) rows_e31_36 (join_rows (by decide) (by decide) rows_e31_40 rows_e31_44)))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e31 : checkSafe (rep 3 ++ branch 3 true) t_e31 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e31_0 : checkPrefRange (rep 3 ++ branch 3 true) t_e31 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e31_8 : checkPrefRange (rep 3 ++ branch 3 true) t_e31 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e31_16 : checkPrefRange (rep 3 ++ branch 3 true) t_e31 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e31_24 : checkPrefRange (rep 3 ++ branch 3 true) t_e31 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e31_32 : checkPrefRange (rep 3 ++ branch 3 true) t_e31 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e31_40 : checkPrefRange (rep 3 ++ branch 3 true) t_e31 40 45=true := by decide +kernel
private theorem pref_e31 : checkPrefixes (rep 3 ++ branch 3 true) t_e31 = true := (join_pref (by decide) (by decide) pre_e31_0 (join_pref (by decide) (by decide) pre_e31_8 (join_pref (by decide) (by decide) pre_e31_16 (join_pref (by decide) (by decide) pre_e31_24 (join_pref (by decide) (by decide) pre_e31_32 pre_e31_40)))))
def cert_e31 : Certified (rep 3 ++ branch 3 true) := ⟨t_e31,rows_e31,safe_e31,pref_e31⟩
end OSP.UlamExact
