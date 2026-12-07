import UlamTable

namespace OSP.UlamExact
private def t_ret5 : Table := #[41965779809145742938,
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
426,
46,
106,
14,
26,
6,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_0 : checkRows (rep 5 ++ qshort 5) t_ret5 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_4 : checkRows (rep 5 ++ qshort 5) t_ret5 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_8 : checkRows (rep 5 ++ qshort 5) t_ret5 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_12 : checkRows (rep 5 ++ qshort 5) t_ret5 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_16 : checkRows (rep 5 ++ qshort 5) t_ret5 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_20 : checkRows (rep 5 ++ qshort 5) t_ret5 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_24 : checkRows (rep 5 ++ qshort 5) t_ret5 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_28 : checkRows (rep 5 ++ qshort 5) t_ret5 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_32 : checkRows (rep 5 ++ qshort 5) t_ret5 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_36 : checkRows (rep 5 ++ qshort 5) t_ret5 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_40 : checkRows (rep 5 ++ qshort 5) t_ret5 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_44 : checkRows (rep 5 ++ qshort 5) t_ret5 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_48 : checkRows (rep 5 ++ qshort 5) t_ret5 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_52 : checkRows (rep 5 ++ qshort 5) t_ret5 52 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_56 : checkRows (rep 5 ++ qshort 5) t_ret5 56 60=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_60 : checkRows (rep 5 ++ qshort 5) t_ret5 60 64=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret5_64 : checkRows (rep 5 ++ qshort 5) t_ret5 64 66=true := by decide +kernel
private theorem rows_ret5 : checkRows (rep 5 ++ qshort 5) t_ret5 0 ((rep 5 ++ qshort 5).length+1)=true :=
  (join_rows (by decide) (by decide) rows_ret5_0 (join_rows (by decide) (by decide) rows_ret5_4 (join_rows (by decide) (by decide) rows_ret5_8 (join_rows (by decide) (by decide) rows_ret5_12 (join_rows (by decide) (by decide) rows_ret5_16 (join_rows (by decide) (by decide) rows_ret5_20 (join_rows (by decide) (by decide) rows_ret5_24 (join_rows (by decide) (by decide) rows_ret5_28 (join_rows (by decide) (by decide) rows_ret5_32 (join_rows (by decide) (by decide) rows_ret5_36 (join_rows (by decide) (by decide) rows_ret5_40 (join_rows (by decide) (by decide) rows_ret5_44 (join_rows (by decide) (by decide) rows_ret5_48 (join_rows (by decide) (by decide) rows_ret5_52 (join_rows (by decide) (by decide) rows_ret5_56 (join_rows (by decide) (by decide) rows_ret5_60 rows_ret5_64))))))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_ret5 : checkSafe (rep 5 ++ qshort 5) t_ret5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret5_0 : checkPrefRange (rep 5 ++ qshort 5) t_ret5 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret5_8 : checkPrefRange (rep 5 ++ qshort 5) t_ret5 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret5_16 : checkPrefRange (rep 5 ++ qshort 5) t_ret5 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret5_24 : checkPrefRange (rep 5 ++ qshort 5) t_ret5 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret5_32 : checkPrefRange (rep 5 ++ qshort 5) t_ret5 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret5_40 : checkPrefRange (rep 5 ++ qshort 5) t_ret5 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret5_48 : checkPrefRange (rep 5 ++ qshort 5) t_ret5 48 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret5_56 : checkPrefRange (rep 5 ++ qshort 5) t_ret5 56 64=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret5_64 : checkPrefRange (rep 5 ++ qshort 5) t_ret5 64 66=true := by decide +kernel
private theorem pref_ret5 : checkPrefixes (rep 5 ++ qshort 5) t_ret5 = true := (join_pref (by decide) (by decide) pre_ret5_0 (join_pref (by decide) (by decide) pre_ret5_8 (join_pref (by decide) (by decide) pre_ret5_16 (join_pref (by decide) (by decide) pre_ret5_24 (join_pref (by decide) (by decide) pre_ret5_32 (join_pref (by decide) (by decide) pre_ret5_40 (join_pref (by decide) (by decide) pre_ret5_48 (join_pref (by decide) (by decide) pre_ret5_56 pre_ret5_64))))))))
def cert_ret5 : Certified (rep 5 ++ qshort 5) := ⟨t_ret5,rows_ret5,safe_ret5,pref_ret5⟩
end OSP.UlamExact
