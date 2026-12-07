import UlamTable

namespace OSP.UlamExact
private def t_e51 : Table := #[28787844653016666,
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
private theorem rows_e51_0 : checkRows (rep 5 ++ branch 5 true) t_e51 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_4 : checkRows (rep 5 ++ branch 5 true) t_e51 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_8 : checkRows (rep 5 ++ branch 5 true) t_e51 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_12 : checkRows (rep 5 ++ branch 5 true) t_e51 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_16 : checkRows (rep 5 ++ branch 5 true) t_e51 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_20 : checkRows (rep 5 ++ branch 5 true) t_e51 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_24 : checkRows (rep 5 ++ branch 5 true) t_e51 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_28 : checkRows (rep 5 ++ branch 5 true) t_e51 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_32 : checkRows (rep 5 ++ branch 5 true) t_e51 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_36 : checkRows (rep 5 ++ branch 5 true) t_e51 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_40 : checkRows (rep 5 ++ branch 5 true) t_e51 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_44 : checkRows (rep 5 ++ branch 5 true) t_e51 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_48 : checkRows (rep 5 ++ branch 5 true) t_e51 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_52 : checkRows (rep 5 ++ branch 5 true) t_e51 52 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e51_56 : checkRows (rep 5 ++ branch 5 true) t_e51 56 57=true := by decide +kernel
private theorem rows_e51 : checkRows (rep 5 ++ branch 5 true) t_e51 0 ((rep 5 ++ branch 5 true).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e51_0 (join_rows (by decide) (by decide) rows_e51_4 (join_rows (by decide) (by decide) rows_e51_8 (join_rows (by decide) (by decide) rows_e51_12 (join_rows (by decide) (by decide) rows_e51_16 (join_rows (by decide) (by decide) rows_e51_20 (join_rows (by decide) (by decide) rows_e51_24 (join_rows (by decide) (by decide) rows_e51_28 (join_rows (by decide) (by decide) rows_e51_32 (join_rows (by decide) (by decide) rows_e51_36 (join_rows (by decide) (by decide) rows_e51_40 (join_rows (by decide) (by decide) rows_e51_44 (join_rows (by decide) (by decide) rows_e51_48 (join_rows (by decide) (by decide) rows_e51_52 rows_e51_56))))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e51 : checkSafe (rep 5 ++ branch 5 true) t_e51 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e51_0 : checkPrefRange (rep 5 ++ branch 5 true) t_e51 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e51_8 : checkPrefRange (rep 5 ++ branch 5 true) t_e51 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e51_16 : checkPrefRange (rep 5 ++ branch 5 true) t_e51 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e51_24 : checkPrefRange (rep 5 ++ branch 5 true) t_e51 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e51_32 : checkPrefRange (rep 5 ++ branch 5 true) t_e51 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e51_40 : checkPrefRange (rep 5 ++ branch 5 true) t_e51 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e51_48 : checkPrefRange (rep 5 ++ branch 5 true) t_e51 48 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e51_56 : checkPrefRange (rep 5 ++ branch 5 true) t_e51 56 57=true := by decide +kernel
private theorem pref_e51 : checkPrefixes (rep 5 ++ branch 5 true) t_e51 = true := (join_pref (by decide) (by decide) pre_e51_0 (join_pref (by decide) (by decide) pre_e51_8 (join_pref (by decide) (by decide) pre_e51_16 (join_pref (by decide) (by decide) pre_e51_24 (join_pref (by decide) (by decide) pre_e51_32 (join_pref (by decide) (by decide) pre_e51_40 (join_pref (by decide) (by decide) pre_e51_48 pre_e51_56)))))))
def cert_e51 : Certified (rep 5 ++ branch 5 true) := ⟨t_e51,rows_e51,safe_e51,pref_e51⟩
end OSP.UlamExact
