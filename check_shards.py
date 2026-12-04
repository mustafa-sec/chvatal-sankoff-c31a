"""Kernel-check every packed Bellman row and independently replay each proof."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os
import subprocess
import time
from pathlib import Path
from kernelbench import keys

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=3)
    ap.add_argument('--wait-for-data',action='store_true')
    ap.add_argument('--recheck',action='store_true')
    args=ap.parse_args()
    root=Path(__file__).resolve().parent
    directory=root/'kernel'
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[directory,root/'.lake/build/lib/lean'])))
    def run(idx):
        cmd=[str(root/'.lake/build/bin/kernelProofs'),str(directory),str(idx),'1']
        logs=[]
        for command in ([cmd,['leanchecker','-v',f'Checked{idx}']] if args.recheck else [cmd]):
            log=subprocess.run(command,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if log.returncode:
                raise RuntimeError((idx,log.stdout.decode(errors='replace')[-1800:]))
            logs.extend(log.stdout.decode().splitlines())
        return ' | '.join(logs)
    remaining={i:{key//64 for j in range(64*i,64*i+64) for key in keys(j)} for i in range(512)}
    jobs=set()
    with ThreadPoolExecutor(args.jobs) as ex:
        while remaining or jobs:
            available={int(p.stem[4:]) for p in directory.glob('Rows*.olean')}
            for idx in list(remaining):
                if len(jobs)>=args.jobs:
                    break
                if remaining[idx] <= available:
                    jobs.add(ex.submit(run,idx))
                    del remaining[idx]
            if jobs:
                done,jobs=wait(jobs,return_when=FIRST_COMPLETED)
                for fut in done:
                    print(fut.result(),flush=True)
            elif args.wait_for_data:
                time.sleep(1)
            else:
                raise FileNotFoundError(f'missing row data for {list(remaining)[:4]}')
if __name__=='__main__':
    main()
